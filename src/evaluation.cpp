/**
 * @file evaluation.cpp
 * @brief Expression evaluation implementation for the Scheme interpreter
 * @author luke36
 * 
 * This file implements evaluation methods for all expression types in the Scheme
 * interpreter. Functions are organized according to ExprType enumeration order
 * from Def.hpp for consistency and maintainability.
 */

#include "value.hpp"
#include "expr.hpp" 
#include "RE.hpp"
#include "syntax.hpp"
#include <cstring>
#include <vector>
#include <map>
#include <climits>

extern std::map<std::string, ExprType> primitives;
extern std::map<std::string, ExprType> reserved_words;

Value Fixnum::eval(Assoc &e) { // evaluation of a fixnum
    return IntegerV(n);
}

Value RationalNum::eval(Assoc &e) { // evaluation of a rational number
    return RationalV(numerator, denominator);
}

Value StringExpr::eval(Assoc &e) { // evaluation of a string
    return StringV(s);
}

Value True::eval(Assoc &e) { // evaluation of #t
    return BooleanV(true);
}

Value False::eval(Assoc &e) { // evaluation of #f
    return BooleanV(false);
}

Value MakeVoid::eval(Assoc &e) { // (void)
    return VoidV();
}

Value Exit::eval(Assoc &e) { // (exit)
    return TerminateV();
}

Value Unary::eval(Assoc &e) { // evaluation of single-operator primitive
    return evalRator(rand->eval(e));
}

Value Binary::eval(Assoc &e) { // evaluation of two-operators primitive
    return evalRator(rand1->eval(e), rand2->eval(e));
}

Value Variadic::eval(Assoc &e) { // evaluation of multi-operator primitive
    std::vector<Value> args;
    for (const auto& expr : rands) {
        args.push_back(expr->eval(e));
    }
    return evalRator(args);
}

Value Var::eval(Assoc &e) { // evaluation of variable
    // TODO: TO identify the invalid variable
    // We request all valid variable just need to be a symbol,you should promise:
    //The first character of a variable name cannot be a digit or any character from the set: {.@}
    //If a string can be recognized as a number, it will be prioritized as a number. For example: 1, -1, +123, .123, +124., 1e-3
    //Variable names can overlap with primitives and reserve_words
    //Variable names can contain any non-whitespace characters except #, ', ", `, but the first character cannot be a digit
    //When a variable is not defined in the current scope, your interpreter should output RuntimeError
    
    Value matched_value = find(x, e);
    if (matched_value.get() == nullptr) {
        if (primitives.count(x)) {
             static std::map<ExprType, std::pair<Expr, std::vector<std::string>>> primitive_map = {
                    {E_VOID,     {new MakeVoid(), {}}},
                    {E_EXIT,     {new Exit(), {}}},
                    {E_BOOLQ,    {new IsBoolean(new Var("parm")), {"parm"}}},
                    {E_INTQ,     {new IsFixnum(new Var("parm")), {"parm"}}},
                    {E_NULLQ,    {new IsNull(new Var("parm")), {"parm"}}},
                    {E_PAIRQ,    {new IsPair(new Var("parm")), {"parm"}}},
                    {E_PROCQ,    {new IsProcedure(new Var("parm")), {"parm"}}},
                    {E_SYMBOLQ,  {new IsSymbol(new Var("parm")), {"parm"}}},
                    {E_STRINGQ,  {new IsString(new Var("parm")), {"parm"}}},
                    {E_DISPLAY,  {new Display(new Var("parm")), {"parm"}}},
                    {E_PLUS,     {new PlusVar({}),  {}}},
                    {E_MINUS,    {new MinusVar({}), {}}},
                    {E_MUL,      {new MultVar({}),  {}}},
                    {E_DIV,      {new DivVar({}),   {}}},
                    {E_MODULO,   {new Modulo(new Var("parm1"), new Var("parm2")), {"parm1","parm2"}}},
                    {E_EXPT,     {new Expt(new Var("parm1"), new Var("parm2")), {"parm1","parm2"}}},
                    {E_EQQ,      {new EqualVar({}), {}}},
            };

            auto it = primitive_map.find(primitives[x]);
            //TOD0:to PASS THE parameters correctly;
            //COMPLETE THE CODE WITH THE HINT IN IF SENTENCE WITH CORRECT RETURN VALUE
            if (it != primitive_map.end()) {
                return ProcedureV(it->second.second, it->second.first, e);
            }
      }
      throw(RuntimeError("Unbound variable: " + x));
    }
    return matched_value;
}

Value Plus::evalRator(const Value &rand1, const Value &rand2) { // +
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int n1 = dynamic_cast<Integer*>(rand1.get())->n;
        int n2 = dynamic_cast<Integer*>(rand2.get())->n;
        return IntegerV(n1 + n2);
    }
    else if (rand1->v_type == V_RATIONAL && rand2->v_type == V_RATIONAL) {
        Rational* r1 = dynamic_cast<Rational*>(rand1.get());
        Rational* r2 = dynamic_cast<Rational*>(rand2.get());
        int numerator = r1->numerator * r2->denominator + r2->numerator * r1->denominator;
        int denominator = r1->denominator * r2->denominator;
        return RationalV(numerator, denominator);
    }
    else if (rand1->v_type == V_RATIONAL && rand2->v_type == V_INT) {
        Rational* r1 = dynamic_cast<Rational*>(rand1.get());
        int n2 = dynamic_cast<Integer*>(rand2.get())->n;
        int numerator = r1->numerator + n2 * r1->denominator;
        int denominator = r1->denominator;
        return RationalV(numerator, denominator);
    }
    else if (rand1->v_type == V_INT && rand2->v_type == V_RATIONAL) {
        int n1 = dynamic_cast<Integer*>(rand1.get())->n;
        Rational* r2 = dynamic_cast<Rational*>(rand2.get());
        int numerator = n1 * r2->denominator + r2->numerator;
        int denominator = r2->denominator;
        return RationalV(numerator, denominator);
    }
    throw(RuntimeError("Wrong typename"));
}

Value Minus::evalRator(const Value &rand1, const Value &rand2) { // -
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int n1 = dynamic_cast<Integer*>(rand1.get())->n;
        int n2 = dynamic_cast<Integer*>(rand2.get())->n;
        return IntegerV(n1 - n2);
    }
    else if (rand1->v_type == V_RATIONAL && rand2->v_type == V_RATIONAL) {
        Rational* r1 = dynamic_cast<Rational*>(rand1.get());
        Rational* r2 = dynamic_cast<Rational*>(rand2.get());
        int numerator = r1->numerator * r2->denominator - r2->numerator * r1->denominator;
        int denominator = r1->denominator * r2->denominator;
        return RationalV(numerator, denominator);
    }
    else if (rand1->v_type == V_RATIONAL && rand2->v_type == V_INT) {
        Rational* r1 = dynamic_cast<Rational*>(rand1.get());
        int n2 = dynamic_cast<Integer*>(rand2.get())->n;
        int numerator = r1->numerator - n2 * r1->denominator;
        int denominator = r1->denominator;
        return RationalV(numerator, denominator);
    }
    else if (rand1->v_type == V_INT && rand2->v_type == V_RATIONAL) {
        int n1 = dynamic_cast<Integer*>(rand1.get())->n;
        Rational* r2 = dynamic_cast<Rational*>(rand2.get());
        int numerator = n1 * r2->denominator - r2->numerator;
        int denominator = r2->denominator;
        return RationalV(numerator, denominator);
    }
    throw(RuntimeError("Wrong typename"));
}

Value Mult::evalRator(const Value &rand1, const Value &rand2) { // *
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int n1 = dynamic_cast<Integer*>(rand1.get())->n;
        int n2 = dynamic_cast<Integer*>(rand2.get())->n;
        return IntegerV(n1 * n2);
    }
    else if (rand1->v_type == V_RATIONAL && rand2->v_type == V_RATIONAL) {
        Rational* r1 = dynamic_cast<Rational*>(rand1.get());
        Rational* r2 = dynamic_cast<Rational*>(rand2.get());
        int numerator = r1->numerator * r2->numerator;
        int denominator = r1->denominator * r2->denominator;
        return RationalV(numerator, denominator);
    }
    else if (rand1->v_type == V_RATIONAL && rand2->v_type == V_INT) {
        Rational* r1 = dynamic_cast<Rational*>(rand1.get());
        int n2 = dynamic_cast<Integer*>(rand2.get())->n;
        int numerator = r1->numerator * n2;
        int denominator = r1->denominator;
        return RationalV(numerator, denominator);
    }
    else if (rand1->v_type == V_INT && rand2->v_type == V_RATIONAL) {
        int n1 = dynamic_cast<Integer*>(rand1.get())->n;
        Rational* r2 = dynamic_cast<Rational*>(rand2.get());
        int numerator = n1 * r2->numerator;
        int denominator = r2->denominator;
        return RationalV(numerator, denominator);
    }
    throw(RuntimeError("Wrong typename"));
}

Value Div::evalRator(const Value &rand1, const Value &rand2) { // /
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int n1 = dynamic_cast<Integer*>(rand1.get())->n;
        int n2 = dynamic_cast<Integer*>(rand2.get())->n;
        if (n2 == 0) {
            throw(RuntimeError("Division by zero"));
        }
        return RationalV(n1, n2);
    }
    else if (rand1->v_type == V_RATIONAL && rand2->v_type == V_RATIONAL) {
        Rational* r1 = dynamic_cast<Rational*>(rand1.get());
        Rational* r2 = dynamic_cast<Rational*>(rand2.get());
        if (r2->numerator == 0) {
            throw(RuntimeError("Division by zero"));
        }
        int numerator = r1->numerator * r2->denominator;
        int denominator = r1->denominator * r2->numerator;
        return RationalV(numerator, denominator);
    }
    else if (rand1->v_type == V_RATIONAL && rand2->v_type == V_INT) {
        Rational* r1 = dynamic_cast<Rational*>(rand1.get());
        int n2 = dynamic_cast<Integer*>(rand2.get())->n;
        if (n2 == 0) {
            throw(RuntimeError("Division by zero"));
        }
        int numerator = r1->numerator;
        int denominator = r1->denominator * n2;
        return RationalV(numerator, denominator);
    }
    else if (rand1->v_type == V_INT && rand2->v_type == V_RATIONAL) {
        int n1 = dynamic_cast<Integer*>(rand1.get())->n;
        Rational* r2 = dynamic_cast<Rational*>(rand2.get());
        if (r2->numerator == 0) {
            throw(RuntimeError("Division by zero"));
        }
        int numerator = n1 * r2->denominator;
        int denominator = r2->numerator;
        return RationalV(numerator, denominator);
    }
    throw(RuntimeError("Wrong typename"));
}

Value Modulo::evalRator(const Value &rand1, const Value &rand2) { // modulo
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int dividend = dynamic_cast<Integer*>(rand1.get())->n;
        int divisor = dynamic_cast<Integer*>(rand2.get())->n;
        if (divisor == 0) {
            throw(RuntimeError("Division by zero"));
        }
        return IntegerV(dividend % divisor);
    }
    throw(RuntimeError("modulo is only defined for integers"));
}

Value PlusVar::evalRator(const std::vector<Value> &args) { // + with multiple args
    if (args.size() == 0) {
        return IntegerV(0);
    }
    if (args.size() == 1) {
        return args[0];
    }
    
    Value result = args[0];
    for (size_t i = 1; i < args.size(); i++) {
        Plus plus_op(Expr(nullptr), Expr(nullptr));
        result = plus_op.evalRator(result, args[i]);
    }
    return result;
}

Value MinusVar::evalRator(const std::vector<Value> &args) { // - with multiple args
    if (args.size() == 0) {
        throw(RuntimeError("Wrong number of arguments for -"));
    }
    if (args.size() == 1) {
        // Negation: -x
        if (args[0]->v_type == V_INT) {
            int n = dynamic_cast<Integer*>(args[0].get())->n;
            return IntegerV(-n);
        }
        else if (args[0]->v_type == V_RATIONAL) {
            Rational* r = dynamic_cast<Rational*>(args[0].get());
            return RationalV(-r->numerator, r->denominator);
        }
        throw(RuntimeError("Wrong typename"));
    }
    
    Value result = args[0];
    for (size_t i = 1; i < args.size(); i++) {
        Minus minus_op(Expr(nullptr), Expr(nullptr));
        result = minus_op.evalRator(result, args[i]);
    }
    return result;
}

Value MultVar::evalRator(const std::vector<Value> &args) { // * with multiple args
    if (args.size() == 0) {
        return IntegerV(1);
    }
    if (args.size() == 1) {
        return args[0];
    }
    
    Value result = args[0];
    for (size_t i = 1; i < args.size(); i++) {
        Mult mult_op(Expr(nullptr), Expr(nullptr));
        result = mult_op.evalRator(result, args[i]);
    }
    return result;
}

Value DivVar::evalRator(const std::vector<Value> &args) { // / with multiple args
    if (args.size() == 0) {
        throw(RuntimeError("Wrong number of arguments for /"));
    }
    if (args.size() == 1) {
        // Reciprocal: 1/x
        if (args[0]->v_type == V_INT) {
            int n = dynamic_cast<Integer*>(args[0].get())->n;
            if (n == 0) {
                throw(RuntimeError("Division by zero"));
            }
            return RationalV(1, n);
        }
        else if (args[0]->v_type == V_RATIONAL) {
            Rational* r = dynamic_cast<Rational*>(args[0].get());
            if (r->numerator == 0) {
                throw(RuntimeError("Division by zero"));
            }
            return RationalV(r->denominator, r->numerator);
        }
        throw(RuntimeError("Wrong typename"));
    }
    
    Value result = args[0];
    for (size_t i = 1; i < args.size(); i++) {
        Div div_op(Expr(nullptr), Expr(nullptr));
        result = div_op.evalRator(result, args[i]);
    }
    return result;
}

Value Expt::evalRator(const Value &rand1, const Value &rand2) { // expt
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int base = dynamic_cast<Integer*>(rand1.get())->n;
        int exponent = dynamic_cast<Integer*>(rand2.get())->n;
        
        if (exponent < 0) {
            throw(RuntimeError("Negative exponent not supported for integers"));
        }
        if (base == 0 && exponent == 0) {
            throw(RuntimeError("0^0 is undefined"));
        }
        
        long long result = 1;
        long long b = base;
        int exp = exponent;
        
        while (exp > 0) {
            if (exp % 2 == 1) {
                result *= b;
                if (result > INT_MAX || result < INT_MIN) {
                    throw(RuntimeError("Integer overflow in expt"));
                }
            }
            b *= b;
            if (b > INT_MAX || b < INT_MIN) {
                if (exp > 1) {
                    throw(RuntimeError("Integer overflow in expt"));
                }
            }
            exp /= 2;
        }
        
        return IntegerV((int)result);
    }
    throw(RuntimeError("Wrong typename"));
}

//A FUNCTION TO SIMPLIFY THE COMPARISON WITH INTEGER AND RATIONAL NUMBER
int compareNumericValues(const Value &v1, const Value &v2) {
    if (v1->v_type == V_INT && v2->v_type == V_INT) {
        int n1 = dynamic_cast<Integer*>(v1.get())->n;
        int n2 = dynamic_cast<Integer*>(v2.get())->n;
        return (n1 < n2) ? -1 : (n1 > n2) ? 1 : 0;
    }
    else if (v1->v_type == V_RATIONAL && v2->v_type == V_INT) {
        Rational* r1 = dynamic_cast<Rational*>(v1.get());
        int n2 = dynamic_cast<Integer*>(v2.get())->n;
        int left = r1->numerator;
        int right = n2 * r1->denominator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    else if (v1->v_type == V_INT && v2->v_type == V_RATIONAL) {
        int n1 = dynamic_cast<Integer*>(v1.get())->n;
        Rational* r2 = dynamic_cast<Rational*>(v2.get());
        int left = n1 * r2->denominator;
        int right = r2->numerator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    else if (v1->v_type == V_RATIONAL && v2->v_type == V_RATIONAL) {
        Rational* r1 = dynamic_cast<Rational*>(v1.get());
        Rational* r2 = dynamic_cast<Rational*>(v2.get());
        int left = r1->numerator * r2->denominator;
        int right = r2->numerator * r1->denominator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    throw RuntimeError("Wrong typename in numeric comparison");
}

Value Less::evalRator(const Value &rand1, const Value &rand2) { // <
    int result = compareNumericValues(rand1, rand2);
    return BooleanV(result < 0);
}

Value LessEq::evalRator(const Value &rand1, const Value &rand2) { // <=
    int result = compareNumericValues(rand1, rand2);
    return BooleanV(result <= 0);
}

Value Equal::evalRator(const Value &rand1, const Value &rand2) { // =
    int result = compareNumericValues(rand1, rand2);
    return BooleanV(result == 0);
}

Value GreaterEq::evalRator(const Value &rand1, const Value &rand2) { // >=
    int result = compareNumericValues(rand1, rand2);
    return BooleanV(result >= 0);
}

Value Greater::evalRator(const Value &rand1, const Value &rand2) { // >
    int result = compareNumericValues(rand1, rand2);
    return BooleanV(result > 0);
}

Value LessVar::evalRator(const std::vector<Value> &args) { // < with multiple args
    if (args.size() < 2) {
        throw(RuntimeError("Wrong number of arguments for <"));
    }
    for (size_t i = 0; i < args.size() - 1; i++) {
        int result = compareNumericValues(args[i], args[i + 1]);
        if (result >= 0) {
            return BooleanV(false);
        }
    }
    return BooleanV(true);
}

Value LessEqVar::evalRator(const std::vector<Value> &args) { // <= with multiple args
    if (args.size() < 2) {
        throw(RuntimeError("Wrong number of arguments for <="));
    }
    for (size_t i = 0; i < args.size() - 1; i++) {
        int result = compareNumericValues(args[i], args[i + 1]);
        if (result > 0) {
            return BooleanV(false);
        }
    }
    return BooleanV(true);
}

Value EqualVar::evalRator(const std::vector<Value> &args) { // = with multiple args
    if (args.size() < 2) {
        throw(RuntimeError("Wrong number of arguments for ="));
    }
    for (size_t i = 0; i < args.size() - 1; i++) {
        int result = compareNumericValues(args[i], args[i + 1]);
        if (result != 0) {
            return BooleanV(false);
        }
    }
    return BooleanV(true);
}

Value GreaterEqVar::evalRator(const std::vector<Value> &args) { // >= with multiple args
    if (args.size() < 2) {
        throw(RuntimeError("Wrong number of arguments for >="));
    }
    for (size_t i = 0; i < args.size() - 1; i++) {
        int result = compareNumericValues(args[i], args[i + 1]);
        if (result < 0) {
            return BooleanV(false);
        }
    }
    return BooleanV(true);
}

Value GreaterVar::evalRator(const std::vector<Value> &args) { // > with multiple args
    if (args.size() < 2) {
        throw(RuntimeError("Wrong number of arguments for >"));
    }
    for (size_t i = 0; i < args.size() - 1; i++) {
        int result = compareNumericValues(args[i], args[i + 1]);
        if (result <= 0) {
            return BooleanV(false);
        }
    }
    return BooleanV(true);
}

Value Cons::evalRator(const Value &rand1, const Value &rand2) { // cons
    return PairV(rand1, rand2);
}

Value ListFunc::evalRator(const std::vector<Value> &args) { // list function
    if (args.size() == 0) {
        return NullV();
    }
    
    Value result = NullV();
    for (int i = args.size() - 1; i >= 0; i--) {
        result = PairV(args[i], result);
    }
    return result;
}

Value IsList::evalRator(const Value &rand) { // list?
    if (rand->v_type == V_NULL) {
        return BooleanV(true);
    }
    if (rand->v_type != V_PAIR) {
        return BooleanV(false);
    }
    
    // Check if it's a proper list (ends with null)
    Value current = rand;
    while (current->v_type == V_PAIR) {
        Pair* pair = dynamic_cast<Pair*>(current.get());
        current = pair->cdr;
    }
    return BooleanV(current->v_type == V_NULL);
}

Value Car::evalRator(const Value &rand) { // car
    if (rand->v_type != V_PAIR) {
        throw(RuntimeError("car expects a pair"));
    }
    Pair* pair = dynamic_cast<Pair*>(rand.get());
    return pair->car;
}

Value Cdr::evalRator(const Value &rand) { // cdr
    if (rand->v_type != V_PAIR) {
        throw(RuntimeError("cdr expects a pair"));
    }
    Pair* pair = dynamic_cast<Pair*>(rand.get());
    return pair->cdr;
}

Value SetCar::evalRator(const Value &rand1, const Value &rand2) { // set-car!
    if (rand1->v_type != V_PAIR) {
        throw(RuntimeError("set-car! expects a pair"));
    }
    Pair* pair = dynamic_cast<Pair*>(rand1.get());
    pair->car = rand2;
    return VoidV();
}

Value SetCdr::evalRator(const Value &rand1, const Value &rand2) { // set-cdr!
    if (rand1->v_type != V_PAIR) {
        throw(RuntimeError("set-cdr! expects a pair"));
    }
    Pair* pair = dynamic_cast<Pair*>(rand1.get());
    pair->cdr = rand2;
    return VoidV();
}

Value IsEq::evalRator(const Value &rand1, const Value &rand2) { // eq?
    // Check if type is Integer
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        return BooleanV((dynamic_cast<Integer*>(rand1.get())->n) == (dynamic_cast<Integer*>(rand2.get())->n));
    }
    // Check if type is Boolean
    else if (rand1->v_type == V_BOOL && rand2->v_type == V_BOOL) {
        return BooleanV((dynamic_cast<Boolean*>(rand1.get())->b) == (dynamic_cast<Boolean*>(rand2.get())->b));
    }
    // Check if type is Symbol
    else if (rand1->v_type == V_SYM && rand2->v_type == V_SYM) {
        return BooleanV((dynamic_cast<Symbol*>(rand1.get())->s) == (dynamic_cast<Symbol*>(rand2.get())->s));
    }
    // Check if type is Null or Void
    else if ((rand1->v_type == V_NULL && rand2->v_type == V_NULL) ||
             (rand1->v_type == V_VOID && rand2->v_type == V_VOID)) {
        return BooleanV(true);
    } else {
        return BooleanV(rand1.get() == rand2.get());
    }
}

Value IsBoolean::evalRator(const Value &rand) { // boolean?
    return BooleanV(rand->v_type == V_BOOL);
}

Value IsFixnum::evalRator(const Value &rand) { // number?
    return BooleanV(rand->v_type == V_INT);
}

Value IsNull::evalRator(const Value &rand) { // null?
    return BooleanV(rand->v_type == V_NULL);
}

Value IsPair::evalRator(const Value &rand) { // pair?
    return BooleanV(rand->v_type == V_PAIR);
}

Value IsProcedure::evalRator(const Value &rand) { // procedure?
    return BooleanV(rand->v_type == V_PROC);
}

Value IsSymbol::evalRator(const Value &rand) { // symbol?
    return BooleanV(rand->v_type == V_SYM);
}

Value IsString::evalRator(const Value &rand) { // string?
    return BooleanV(rand->v_type == V_STRING);
}

Value Begin::eval(Assoc &e) {
    Value result = VoidV();
    for (const auto& expr : es) {
        result = expr->eval(e);
    }
    return result;
}

Value Quote::eval(Assoc& e) {
    // Convert syntax to value
    if (auto number = dynamic_cast<Number*>(s.get())) {
        return IntegerV(number->n);
    }
    else if (auto rational = dynamic_cast<RationalSyntax*>(s.get())) {
        return RationalV(rational->numerator, rational->denominator);
    }
    else if (auto string = dynamic_cast<StringSyntax*>(s.get())) {
        return StringV(string->s);
    }
    else if (auto true_sym = dynamic_cast<TrueSyntax*>(s.get())) {
        return BooleanV(true);
    }
    else if (auto false_sym = dynamic_cast<FalseSyntax*>(s.get())) {
        return BooleanV(false);
    }
    else if (auto symbol = dynamic_cast<SymbolSyntax*>(s.get())) {
        return SymbolV(symbol->s);
    }
    else if (auto list = dynamic_cast<List*>(s.get())) {
        // Convert list syntax to value
        Value result = NullV();
        for (int i = list->stxs.size() - 1; i >= 0; i--) {
            Quote quote_expr(list->stxs[i]);
            Value element = quote_expr.eval(e);
            result = PairV(element, result);
        }
        return result;
    }
    throw(RuntimeError("Unsupported quote type"));
}

Value AndVar::eval(Assoc &e) { // and with short-circuit evaluation
    for (const auto& expr : rands) {
        Value result = expr->eval(e);
        if (result->v_type != V_BOOL || !dynamic_cast<Boolean*>(result.get())->b) {
            return BooleanV(false);
        }
    }
    return BooleanV(true);
}

Value OrVar::eval(Assoc &e) { // or with short-circuit evaluation
    for (const auto& expr : rands) {
        Value result = expr->eval(e);
        if (result->v_type == V_BOOL && dynamic_cast<Boolean*>(result.get())->b) {
            return BooleanV(true);
        }
    }
    return BooleanV(false);
}

Value Not::evalRator(const Value &rand) { // not
    if (rand->v_type != V_BOOL) {
        throw(RuntimeError("not expects a boolean"));
    }
    Boolean* bool_val = dynamic_cast<Boolean*>(rand.get());
    return BooleanV(!bool_val->b);
}

Value If::eval(Assoc &e) {
    Value condition = cond->eval(e);
    if (condition->v_type != V_BOOL) {
        throw(RuntimeError("if condition must be boolean"));
    }
    Boolean* bool_val = dynamic_cast<Boolean*>(condition.get());
    if (bool_val->b) {
        return conseq->eval(e);
    } else {
        return alter->eval(e);
    }
}

Value Cond::eval(Assoc &env) {
    for (const auto& clause : clauses) {
        if (clause.size() == 0) continue;
        
        Value condition = clause[0]->eval(env);
        if (condition->v_type != V_BOOL) {
            throw(RuntimeError("cond condition must be boolean"));
        }
        
        Boolean* bool_val = dynamic_cast<Boolean*>(condition.get());
        if (bool_val->b) {
            if (clause.size() == 1) {
                return condition; // Return the condition value if no body
            }
            Value result = VoidV();
            for (size_t i = 1; i < clause.size(); i++) {
                result = clause[i]->eval(env);
            }
            return result;
        }
    }
    return VoidV(); // Return void if no clause matches
}

Value Lambda::eval(Assoc &env) { 
    return ProcedureV(x, e, env);
}

Value Apply::eval(Assoc &e) {
    Value proc_val = rator->eval(e);
    if (proc_val->v_type != V_PROC) {throw RuntimeError("Attempt to apply a non-procedure");}

    //TODO: TO COMPLETE THE CLOSURE LOGIC
    Procedure* clos_ptr = dynamic_cast<Procedure*>(proc_val.get());
    
    //TODO: TO COMPLETE THE ARGUMENT PARSER LOGIC
    std::vector<Value> args;
    for (const auto& expr : rand) {
        args.push_back(expr->eval(e));
    }
    
    if (args.size() != clos_ptr->parameters.size()) throw RuntimeError("Wrong number of arguments");
    
    //TODO: TO COMPLETE THE PARAMETERS' ENVIRONMENT LOGIC
    Assoc param_env = clos_ptr->env;
    for (size_t i = 0; i < clos_ptr->parameters.size(); i++) {
        param_env = extend(clos_ptr->parameters[i], args[i], param_env);
    }

    return clos_ptr->e->eval(param_env);
}

Value Define::eval(Assoc &env) {
    Value value = e->eval(env);
    modify(var, value, env);
    return value;
}

Value Let::eval(Assoc &env) {
    // Create new environment with bindings
    Assoc new_env = env;
    for (const auto& binding : bind) {
        Value value = binding.second->eval(env);
        new_env = extend(binding.first, value, new_env);
    }
    return body->eval(new_env);
}

Value Letrec::eval(Assoc &env) {
    // Create new environment with uninitialized bindings
    Assoc new_env = env;
    for (const auto& binding : bind) {
        new_env = extend(binding.first, VoidV(), new_env);
    }
    
    // Evaluate and update bindings
    for (const auto& binding : bind) {
        Value value = binding.second->eval(new_env);
        modify(binding.first, value, new_env);
    }
    
    return body->eval(new_env);
}

Value Set::eval(Assoc &env) {
    Value value = e->eval(env);
    modify(var, value, env);
    return VoidV();
}

Value Display::evalRator(const Value &rand) { // display function
    if (rand->v_type == V_STRING) {
        String* str_ptr = dynamic_cast<String*>(rand.get());
        std::cout << str_ptr->s;
    } else {
        rand->show(std::cout);
    }
    
    return VoidV();
}
