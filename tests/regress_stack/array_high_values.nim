# `high`/`low` of an array is a value of the INDEX type: an int, an enum, a char.
import std/syncio
type Color = enum red, green, blue
type ByColor = array[Color, int]
proc show(x: int) = echo x
var a: array[3, int]
var e: array[Color, int]
var c: array[char, int]
show(high(a))
show(a.low)
echo high(a) + 1
let n = high(a) - 1
echo n
echo high(array[2..5, int]) * 2
echo high(e), " ", low(e), " ", e.high
echo high(array[Color, int]), " ", low(array[Color, int])
echo high(ByColor), " ", low(ByColor)
for k in low(ByColor) .. high(ByColor): echo k
echo ord(high(c)), " ", ord(low(c))
