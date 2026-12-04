# `high`/`low` of a fixed array, of a value and of a type, handed to `echo`.
import std/syncio
type A = array[2..5, int]
var a: array[3, int]
echo high(a)
echo a.high
echo low(a)
let h = high(a)
echo h
echo high(A), " ", low(A)
echo high(array[3, int]), " ", low(array[3, int])
echo high([1, 2, 3])
for i in low(A) .. high(A): write stdout, i
echo ""
