module

public import LinePackings.Certificates.Map.AngleKernel
public import Init.Data.Rat

/-! # The angle certificate tables

The angle coordinates are integer millionths of π.  For
each chord we clear the denominators of its slope and intercept to recover
the integer row used by the map checker. Both sets of twelve-line chords
belong to its single strengthened angle system.
-/

@[expose] public section
namespace LinePackings.Certificates.Map

namespace AngleTable

def million (n : Nat) : Rat := (n : Rat) / 1000000

/-- Side count, two upper angle values, and right endpoint of a chord. -/
structure Chord where
  sides : Nat
  leftHeight : Nat
  rightHeight : Nat
  rightEnd : Nat

def Chord.secant (leftEnd : Nat) (strict : Bool) (ch : Chord) : Sec :=
  let slope := (million ch.rightHeight - million ch.leftHeight) /
    (million ch.rightEnd - million leftEnd)
  let intercept := million ch.leftHeight - slope * million leftEnd
  let scale := Nat.lcm slope.den intercept.den
  let integer := (intercept * scale).num
  ⟨ch.sides, scale, (slope * scale).num.toNat, integer.toNat, (-integer).toNat, strict⟩

structure Row where
  order : Nat
  lower : Nat
  upper : Nat
  upperTight : Nat
  capNum : Nat
  capDen : Nat
  strict : Bool
  chords : List Chord

def Row.params (r : Row) : Par :=
  let l := million r.lower
  let h := million r.upper
  let h' := million r.upperTight
  ⟨r.order, l.num.toNat, l.den, h.num.toNat, h.den, h'.num.toNat, h'.den, r.strict,
    r.capNum, r.capDen, r.strict, r.chords.map (Chord.secant r.lower r.strict)⟩

def eight : Row := ⟨8, 371419, 376974, 376974, 1101769, 1000000, false,
  [⟨4,568616,579153,376974⟩, ⟨5,700483,717428,376974⟩,
   ⟨6,806497,835341,376974⟩, ⟨7,922818,1000000,374531⟩]⟩

def nine : Row := ⟨9, 368673, 373683, 373683, 6841, 6250, false,
  [⟨4,563465,572891,373683⟩, ⟨5,692392,707291,373683⟩,
   ⟨6,793629,817735,373683⟩, ⟨7,893976,959745,373683⟩]⟩

def ten : Row := ⟨10, 366599, 371112, 371112, 10891, 10000, false,
  [⟨4,559599,568039,371112⟩, ⟨5,686394,699570,371112⟩,
   ⟨6,784380,805019,371112⟩, ⟨7,876511,919089,371112⟩]⟩

def eleven : Row := ⟨11, 363180, 366128, 366128, 270019, 250000, false,
  [⟨4,553268,558723,366128⟩, ⟨5,676704,685045,366128⟩,
   ⟨6,769873,782329,366128⟩, ⟨7,852045,872870,366128⟩,
   ⟨8,958340,1000000,364056⟩]⟩

def elevenFourCycle : Row := ⟨11, 364056, 366128, 366128, 135299, 125000, false,
  [⟨4,554885,558723,366128⟩, ⟨5,679164,685045,366128⟩,
   ⟨6,773510,782329,366128⟩, ⟨7,857925,872870,366128⟩]⟩

def twelve : Row := ⟨12, 359649, 364057, 362047, 500, 467, true,
  [⟨4,546784,554886,364057⟩, ⟨5,666931,679166,364057⟩,
   ⟨6,755707,773513,364057⟩, ⟨7,830315,857931,364057⟩,
   ⟨8,906433,1000000,364056⟩, ⟨4,546784,551181,362047⟩,
   ⟨5,666931,673542,362047⟩, ⟨6,755707,765244,362047⟩,
   ⟨7,830315,844755,362047⟩, ⟨8,906433,936889,362047⟩]⟩

end AngleTable

def par8 : Par := AngleTable.eight.params
def par9 : Par := AngleTable.nine.params
def par10 : Par := AngleTable.ten.params
def par11 : Par := AngleTable.eleven.params
def par11c : Par := AngleTable.elevenFourCycle.params
def par12 : Par := AngleTable.twelve.params

end LinePackings.Certificates.Map
