import Std
namespace Motion.Square

abbrev Point := Int × Int
def turn (o a b : Point) :=
  (a.1-o.1)*(b.2-o.2) - (a.2-o.2)*(b.1-o.1)

/-- The stack is stored newest first. For these integer inputs, the
    program's threshold 10⁻¹³ removes exactly nonpositive turns. The present
    program inserts missing endpoints into their edges after this stage. -/
def push (p : Point) : List Point → List Point
  | a :: o :: rest =>
    if turn o a p ≤ 0 then push p (o :: rest) else p :: a :: o :: rest
  | stack => p :: stack

def run (points : List Point) :=
  ((points.foldl (fun st p => push p st) []).tail).reverse

def hull (sorted : List Point) := run sorted ++ run sorted.reverse

def start : Point := (0,-2)
def goal : Point := (0,2)
def sorted : List Point := [(-2,-2),(-2,2),start,goal,(2,-2),(2,2)]
def interior (p : Point) : Bool :=
  decide (-2 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 2)

theorem missing :
    interior start = false ∧ interior goal = false ∧
    interior ((start.1+goal.1)/2,(start.2+goal.2)/2) = true ∧
    hull sorted = [(-2,-2),(2,-2),(2,2),(-2,2)] ∧
    start ∉ hull sorted ∧ goal ∉ hull sorted := by decide +kernel

end Motion.Square

namespace Motion.Swap

/-- A and B start at (-1,0) and (1,0). In the first nonzero sample of
    the first published program version A=(x/d,y/d) and B=-A, exactly as binary fractions.
    At the time midpoint the interpolated relative vector is
    ((x-d)/d,y/d). The source of these constants is external. -/
def d : Int := 576460752303423488
def x : Int := -576417811109375232
def y : Int := -7874468125648465

theorem cuts_disc : 0 < d ∧ d*d < x*x + y*y ∧
    (x-d)*(x-d) + y*y < 4*d*d := by decide +kernel

end Motion.Swap
