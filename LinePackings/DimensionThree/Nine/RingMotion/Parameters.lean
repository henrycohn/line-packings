module

public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Census.NineCatalogueData
public import LinePackings.DimensionThree.Nine.GramExclusions
public import LinePackings.DimensionThree.Nine.PeelingSelection
import LinePackings.DimensionThree.Nine.CoherenceBound

/-! # The trivalent-ring contact pattern at index 1020 -/

@[expose] public section
namespace LinePackings.NineRingMotion
open RankThreeGram Census

def edges : ℕ := 0x48400841a401404045
def sides : ℕ := 0x545e722f41c341c220e208145e70107086ae0d0000006c0cd0000000000000000042a271703340000004a89c000000000000000062811c000004868080000040680800000204008000000000007258a0000007308a0000000000014f41c00000000000789470000000000048e4a97a04700000133882000001700c200000071002000000000000cd5b4628890000000000010d30c4b08a04868c021a3000001134c35a600c00000000000680430000000000014811c000000000000000000000122841404504508010000003090310600c00000000001009030000003100244600c20801
def joins : List (RotationFaceJoin 9) := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,12,6,13,0⟩,⟨2,11,13,8,0⟩,⟨6,5,15,17,1⟩,⟨6,13,17,10,2⟩,⟨8,9,12,4,9⟩,⟨1,7,14,16,0⟩,⟨12,10,11,13,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
def cuts : List (AngleCut 9) := [
  .sector ⟨0, [2, 4, 6], 2⟩,
  .sector ⟨4, [0, 10, 12, 14], 1⟩,
  .sector ⟨4, [0, 10, 12, 14], 2⟩,
  .sector ⟨4, [0, 10, 12, 14], 3⟩,
  .sector ⟨4, [10, 12, 14, 0], 2⟩,
  .sector ⟨4, [12, 14, 0, 10], 1⟩,
  .sector ⟨10, [2, 17, 12, 4], 1⟩,
  .sector ⟨10, [2, 17, 12, 4], 2⟩,
  .sector ⟨10, [2, 17, 12, 4], 3⟩,
  .sector ⟨10, [17, 12, 4, 2], 1⟩,
  .sector ⟨10, [17, 12, 4, 2], 2⟩,
  .sector ⟨12, [4, 10, 7, 9], 2⟩,
  .sector ⟨12, [4, 10, 7, 9], 3⟩,
  .sector ⟨12, [10, 7, 9, 4], 1⟩,
  .sector ⟨12, [10, 7, 9, 4], 2⟩,
  .sector ⟨12, [7, 9, 4, 10], 1⟩,
  .sector ⟨14, [9, 16, 4], 1⟩]
def motions : List (Motion 9) := [
  Motion.ofRows 9 #[0x1762d31943ad7d8745b94e8a5b8f532b9ca25a01b518000000,0x3311a24db2cfbd074c815c836000175d54330b000000b9913,0x7c8d4112ce88a924442e1d429d9380ba40000074263566405,0xbd65d052cd50bfe44d118042c4f000001127ac229920ccb04,0xb9d9a11d3f4ae2755182bc0000019aa5d258255a70cda1873,0x1282b048c4f0d33b1000000ab3626fc7b09cda21897f99720a,0x12acc98000040000026b8393484e165a44e49a93de7606d1c9,0x76b8c0000017fb6b34c22cce73419cfc13cb1b05677876515,0x5b727d07701339095a21981084c96fe5714f4a082dc3],
  Motion.ofRows 9 #[0xa91d2127b5507627561f3c16ac62e32f9036912cc1bc00000,0x7ced06b376996bce3128617614527e0ed5c084000000622c6,0x12bd694fa4fcde92d2cc489e59be1f78f00000061ee5897fea,0x4e17e2baebcc03cf50818c834ff00000192ea16c9375775a7,0x5b12e6c79131f843d8400000015807d559cc2f2d709ac8a,0x7bf0d1d6cc4a87a00000010c77b5b57acfad05546605f7b07,0x200000543d68000003bc5d47661b53f620a86121edc0d1a060,0x17a4550000012da1e664f984d48f6cf314cc73428385884bef,0x2a0a716b77e4554688a7c72f675cfb94816f3f00e698]]
def finish (g : Grid 9) := motions.any fun m => m.check (PackedGram.pattern edges) g

end LinePackings.NineRingMotion
