module

public import LinePackings.Geometry.Gram.PackedGramCertificates

/-! # Shared scalar obstructions for the eight-line catalogue

Partial edges and their
signed injections are checked independently of the generating search.
-/

@[expose] public section

namespace LinePackings.EightGramObstructions

open PackedGram

def bounds : ScaledIntervals.Bounds := (170292360909946, 182280098693078)

def obstruction0 : Obstruction := ⟨0x64001402464045, ⟨#[0x182410,0x1c0241,0x3410,0x1e0342,0x182510,0x3620,0x362,0x45241,0x21524,0x1c1574,0x102634,0x165742,0x26752,0xe2675,0x6743,0x3674,0x300341,0x801034,0x300362,0x502036,0x700362,0x802036,0x806203,0x3e4152,0x421524,0x6e4152,0x7e4152,0x5e2675,0x726752,0x785267,0x885267,0x603674,0x804367,0x807436,0x803410], .leaf 35 0x102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122⟩⟩

def obstruction1 : Obstruction := ⟨0x45021412424145, ⟨#[0x182410,0x1c0241,0x3620,0x362,0x45241,0x185631,0x4731,0x1473,0xc2654,0x1e6742,0x1e4765,0x300362,0x400362,0x702036,0x982415,0xa82415,0x401473,0x603147,0x904731,0x901473], .split 176286229801512 (.leaf 20 0x102030405060708090a0b0c0d0e0f10111213) (.leaf 19 0x102030405060708090a0c0d0e0f10111213)⟩⟩

def obstruction2 : Obstruction := ⟨0x12464145, ⟨#[0x182410,0x1c0241,0x3410,0x45241,0x282410], .split 176286229801512 (.split 173289295355729 (.leaf 5 0x1020304) (.leaf 5 0x1020304)) (.split 179283164247295 (.leaf 5 0x1020304) (.leaf 5 0x1020304))⟩⟩

def obstruction3 : Obstruction := ⟨0x45020410464145, ⟨#[0x182410,0x1c0241,0x3410,0x1e0342,0x1543,0x4731,0x66542,0xc2654,0x1e6742,0x102674,0x1e4765,0x300341,0x503154,0x603154,0x905431,0x904315,0xa03154,0x401473,0x504731,0x501473,0x507314,0x801473,0x907314,0x464265,0x4c5426,0x5c2654,0x664265,0x6c5426,0x764265,0xac5426,0x503410,0x501034,0x666542,0x6c2654], .split 176286229801512 (.leaf 33 0x102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f12) (.leaf 24 0x102030405060708090b0c0d0e111213141920211a1b1e)⟩⟩

def bank : Array Obstruction := #[obstruction0, obstruction1, obstruction2, obstruction3]

theorem checked : ∀ i : Fin bank.size, (bank[i.val]'i.isLt).check 8 bounds = true := by
  decide +kernel

def group0 : List Hit := [
  ⟨43, 0x64001402464145, 0, ⟨0x76543210, 0x0⟩⟩,
  ⟨45, 0x45021412424145, 1, ⟨0x76543210, 0x0⟩⟩,
  ⟨46, 0x45020412464145, 2, ⟨0x76543210, 0x0⟩⟩,
  ⟨52, 0x45020410464145, 3, ⟨0x76543210, 0x0⟩⟩]

private theorem group0_valid : group0.all (Hit.check 8 bank) = true := by decide +kernel

def hits : List Hit := group0

theorem hits_valid : hits.all (Hit.check 8 bank) = true := group0_valid

end LinePackings.EightGramObstructions
