module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

/-! # Gram checks for row 30597 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram85_right.bind (run row30597Orientation.signs 1 0xa451))).map Grid.toRows)
private def box30597_15_gram97_run0 : Option (Grid 12) := box30597_15_gram97_run0Rows.map Grid.ofRows
private theorem box30597_15_gram97_run0_eq : (box30597_15_gram85_right.bind (run row30597Orientation.signs 1 0xa451)) = box30597_15_gram97_run0 := by decide +kernel

private theorem box30597_15_gram97_run : box30597_15_gram85_right.bind (run row30597Orientation.signs 1 0xa451) = box30597_15_gram97_run0 :=
  box30597_15_gram97_run0_eq

private def box30597_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram97_run0 0 0 1 2 (125563395837799) false).map Grid.toRows)
private def box30597_15_gram97_left : Option (Grid 12) := box30597_15_gram97_leftRows.map Grid.ofRows
private theorem box30597_15_gram97_left_eq : splitChild? row30597Orientation.signs box30597_15_gram97_run0 0 0 1 2 (125563395837799) false = box30597_15_gram97_left := by decide +kernel

private def box30597_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram97_run0 0 0 1 2 (125563395837799) true).map Grid.toRows)
private def box30597_15_gram97_right : Option (Grid 12) := box30597_15_gram97_rightRows.map Grid.ofRows
private theorem box30597_15_gram97_right_eq : splitChild? row30597Orientation.signs box30597_15_gram97_run0 0 0 1 2 (125563395837799) true = box30597_15_gram97_right := by decide +kernel

private def box30597_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram97_left.bind (run row30597Orientation.signs 11 0x31206475547132706410407571526152705260525021))).map Grid.toRows)
private def box30597_15_gram98_run0 : Option (Grid 12) := box30597_15_gram98_run0Rows.map Grid.ofRows
private theorem box30597_15_gram98_run0_eq : (box30597_15_gram97_left.bind (run row30597Orientation.signs 11 0x31206475547132706410407571526152705260525021)) = box30597_15_gram98_run0 := by decide +kernel

private theorem box30597_15_gram98_run : box30597_15_gram97_left.bind (run row30597Orientation.signs 11 0x31206475547132706410407571526152705260525021) = box30597_15_gram98_run0 :=
  box30597_15_gram98_run0_eq

private def box30597_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram98_run0 0 0 1 10 (202002052047305) false).map Grid.toRows)
private def box30597_15_gram98_left : Option (Grid 12) := box30597_15_gram98_leftRows.map Grid.ofRows
private theorem box30597_15_gram98_left_eq : splitChild? row30597Orientation.signs box30597_15_gram98_run0 0 0 1 10 (202002052047305) false = box30597_15_gram98_left := by decide +kernel

private def box30597_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram98_run0 0 0 1 10 (202002052047305) true).map Grid.toRows)
private def box30597_15_gram98_right : Option (Grid 12) := box30597_15_gram98_rightRows.map Grid.ofRows
private theorem box30597_15_gram98_right_eq : splitChild? row30597Orientation.signs box30597_15_gram98_run0 0 0 1 10 (202002052047305) true = box30597_15_gram98_right := by decide +kernel

private def box30597_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram98_left.bind (run row30597Orientation.signs 32 0x73a863b132703160a320321073a863b13160a320321063b1316063b1316063b1316063b16370316073a863b13160a32063b1316063b1316063b1b3706370327073a8b761a320b1a2b0a2a751a251a051))).map Grid.toRows)
private def box30597_15_gram99_run0 : Option (Grid 12) := box30597_15_gram99_run0Rows.map Grid.ofRows
private theorem box30597_15_gram99_run0_eq : (box30597_15_gram98_left.bind (run row30597Orientation.signs 32 0x73a863b132703160a320321073a863b13160a320321063b1316063b1316063b1316063b16370316073a863b13160a32063b1316063b1316063b1b3706370327073a8b761a320b1a2b0a2a751a251a051)) = box30597_15_gram99_run0 := by decide +kernel

private def box30597_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram99_run0.bind (run row30597Orientation.signs 8 0x73a863b132703160a320321073a863b1))).map Grid.toRows)
private def box30597_15_gram99_run32 : Option (Grid 12) := box30597_15_gram99_run32Rows.map Grid.ofRows
private theorem box30597_15_gram99_run32_eq : (box30597_15_gram99_run0.bind (run row30597Orientation.signs 8 0x73a863b132703160a320321073a863b1)) = box30597_15_gram99_run32 := by decide +kernel

private theorem box30597_15_gram99_run : box30597_15_gram98_left.bind (run row30597Orientation.signs 40 0x73a863b132703160a320321073a863b13160a320321063b1316063b1316063b1316063b16370316073a863b13160a32063b1316063b1316063b1b3706370327073a8b761a320b1a2b0a2a751a251a051) = box30597_15_gram99_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0x73a863b132703160a320321073a863b13160a320321063b1316063b1316063b1316063b16370316073a863b13160a32063b1316063b1316063b1b3706370327073a8b761a320b1a2b0a2a751a251a051 box30597_15_gram99_run0_eq (box30597_15_gram99_run32_eq)

private def box30597_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram99_run32 0 0 1 2 (118806054341034) false).map Grid.toRows)
private def box30597_15_gram99_left : Option (Grid 12) := box30597_15_gram99_leftRows.map Grid.ofRows
private theorem box30597_15_gram99_left_eq : splitChild? row30597Orientation.signs box30597_15_gram99_run32 0 0 1 2 (118806054341034) false = box30597_15_gram99_left := by decide +kernel

private def box30597_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram99_run32 0 0 1 2 (118806054341034) true).map Grid.toRows)
private def box30597_15_gram99_right : Option (Grid 12) := box30597_15_gram99_rightRows.map Grid.ofRows
private theorem box30597_15_gram99_right_eq : splitChild? row30597Orientation.signs box30597_15_gram99_run32 0 0 1 2 (118806054341034) true = box30597_15_gram99_right := by decide +kernel

private def box30597_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram99_left.bind (run row30597Orientation.signs 32 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b1603160312043b973a8b493b093b4a2b1a263b14371b361b26163703270b1603160a3203120321043b973a8b093b4a2b1a263b1b361b261a421637032703160a320321073a890b742759764b1a2b0a263b15471b761b261b061a75132703160a3206410321073a84076b1a2715261527052605263b1a251a0514051502132703160a3203210))).map Grid.toRows)
private def box30597_15_gram100_run0 : Option (Grid 12) := box30597_15_gram100_run0Rows.map Grid.ofRows
private theorem box30597_15_gram100_run0_eq : (box30597_15_gram99_left.bind (run row30597Orientation.signs 32 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b1603160312043b973a8b493b093b4a2b1a263b14371b361b26163703270b1603160a3203120321043b973a8b093b4a2b1a263b1b361b261a421637032703160a320321073a890b742759764b1a2b0a263b15471b761b261b061a75132703160a3206410321073a84076b1a2715261527052605263b1a251a0514051502132703160a3203210)) = box30597_15_gram100_run0 := by decide +kernel

private def box30597_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram100_run0.bind (run row30597Orientation.signs 32 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b1603160312043b973a8b493b093b4a2b1a263b14371b361b26163703270b1603160a3203120321043b973a8b093b4a2b1a263b1b361b261a421637032703160a320321073a8))).map Grid.toRows)
private def box30597_15_gram100_run32 : Option (Grid 12) := box30597_15_gram100_run32Rows.map Grid.ofRows
private theorem box30597_15_gram100_run32_eq : (box30597_15_gram100_run0.bind (run row30597Orientation.signs 32 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b1603160312043b973a8b493b093b4a2b1a263b14371b361b26163703270b1603160a3203120321043b973a8b093b4a2b1a263b1b361b261a421637032703160a320321073a8)) = box30597_15_gram100_run32 := by decide +kernel

private def box30597_15_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram100_run32.bind (run row30597Orientation.signs 15 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b16031603120))).map Grid.toRows)
private def box30597_15_gram100_run64 : Option (Grid 12) := box30597_15_gram100_run64Rows.map Grid.ofRows
private theorem box30597_15_gram100_run64_eq : (box30597_15_gram100_run32.bind (run row30597Orientation.signs 15 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b16031603120)) = box30597_15_gram100_run64 := by decide +kernel

private theorem box30597_15_gram100_run : box30597_15_gram99_left.bind (run row30597Orientation.signs 79 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b1603160312043b973a8b493b093b4a2b1a263b14371b361b26163703270b1603160a3203120321043b973a8b093b4a2b1a263b1b361b261a421637032703160a320321073a890b742759764b1a2b0a263b15471b761b261b061a75132703160a3206410321073a84076b1a2715261527052605263b1a251a0514051502132703160a3203210) = box30597_15_gram100_run64 :=
  run_from_eq row30597Orientation.signs 32 47 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b1603160312043b973a8b493b093b4a2b1a263b14371b361b26163703270b1603160a3203120321043b973a8b093b4a2b1a263b1b361b261a421637032703160a320321073a890b742759764b1a2b0a263b15471b761b261b061a75132703160a3206410321073a84076b1a2715261527052605263b1a251a0514051502132703160a3203210 box30597_15_gram100_run0_eq (run_from_eq row30597Orientation.signs 32 15 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b1603160312043b973a8b493b093b4a2b1a263b14371b361b26163703270b1603160a3203120321043b973a8b093b4a2b1a263b1b361b261a421637032703160a320321073a8 box30597_15_gram100_run32_eq (box30597_15_gram100_run64_eq))

def box30597_15_gram100 : Tree 12 := .close 79 0x31b6b394b1743174b493b4a2b1a263b14371b361b2616370b1603160312043b973a8b493b093b4a2b1a263b14371b361b26163703270b1603160a3203120321043b973a8b093b4a2b1a263b1b361b261a421637032703160a320321073a890b742759764b1a2b0a263b15471b761b261b061a75132703160a3206410321073a84076b1a2715261527052605263b1a251a0514051502132703160a3203210
private theorem box30597_15_gram100_checked : box30597_15_gram100.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram100_run (by decide +kernel)

private def box30597_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram99_right.bind (run row30597Orientation.signs 32 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371b761b361b261a6b0637032707360b1603160a3203120321085ba43b973a8b09363b1b871b471b861b761b361637032703160a320321073a890b781a7b57681a542759764b4a2b1a2b0a263b164715471b761b261b061a751327081603160a32073a885a7b1a2a762715261527052605263b1a251a051a62150213160a3203210))).map Grid.toRows)
private def box30597_15_gram101_run0 : Option (Grid 12) := box30597_15_gram101_run0Rows.map Grid.ofRows
private theorem box30597_15_gram101_run0_eq : (box30597_15_gram99_right.bind (run row30597Orientation.signs 32 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371b761b361b261a6b0637032707360b1603160a3203120321085ba43b973a8b09363b1b871b471b861b761b361637032703160a320321073a890b781a7b57681a542759764b4a2b1a2b0a263b164715471b761b261b061a751327081603160a32073a885a7b1a2a762715261527052605263b1a251a051a62150213160a3203210)) = box30597_15_gram101_run0 := by decide +kernel

private def box30597_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram101_run0.bind (run row30597Orientation.signs 32 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371b761b361b261a6b0637032707360b1603160a3203120321085ba43b973a8b09363b1b871b471b861b761b361637032703160a320321073a890b781a7b57681a5))).map Grid.toRows)
private def box30597_15_gram101_run32 : Option (Grid 12) := box30597_15_gram101_run32Rows.map Grid.ofRows
private theorem box30597_15_gram101_run32_eq : (box30597_15_gram101_run0.bind (run row30597Orientation.signs 32 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371b761b361b261a6b0637032707360b1603160a3203120321085ba43b973a8b09363b1b871b471b861b761b361637032703160a320321073a890b781a7b57681a5)) = box30597_15_gram101_run32 := by decide +kernel

private def box30597_15_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram101_run32.bind (run row30597Orientation.signs 32 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371))).map Grid.toRows)
private def box30597_15_gram101_run64 : Option (Grid 12) := box30597_15_gram101_run64Rows.map Grid.ofRows
private theorem box30597_15_gram101_run64_eq : (box30597_15_gram101_run32.bind (run row30597Orientation.signs 32 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371)) = box30597_15_gram101_run64 := by decide +kernel

private def box30597_15_gram101_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram101_run64.bind (run row30597Orientation.signs 1 0x7154))).map Grid.toRows)
private def box30597_15_gram101_run96 : Option (Grid 12) := box30597_15_gram101_run96Rows.map Grid.ofRows
private theorem box30597_15_gram101_run96_eq : (box30597_15_gram101_run64.bind (run row30597Orientation.signs 1 0x7154)) = box30597_15_gram101_run96 := by decide +kernel

private theorem box30597_15_gram101_run : box30597_15_gram99_right.bind (run row30597Orientation.signs 97 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371b761b361b261a6b0637032707360b1603160a3203120321085ba43b973a8b09363b1b871b471b861b761b361637032703160a320321073a890b781a7b57681a542759764b4a2b1a2b0a263b164715471b761b261b061a751327081603160a32073a885a7b1a2a762715261527052605263b1a251a051a62150213160a3203210) = box30597_15_gram101_run96 :=
  run_from_eq row30597Orientation.signs 32 65 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371b761b361b261a6b0637032707360b1603160a3203120321085ba43b973a8b09363b1b871b471b861b761b361637032703160a320321073a890b781a7b57681a542759764b4a2b1a2b0a263b164715471b761b261b061a751327081603160a32073a885a7b1a2a762715261527052605263b1a251a051a62150213160a3203210 box30597_15_gram101_run0_eq (run_from_eq row30597Orientation.signs 32 33 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371b761b361b261a6b0637032707360b1603160a3203120321085ba43b973a8b09363b1b871b471b861b761b361637032703160a320321073a890b781a7b57681a5 box30597_15_gram101_run32_eq (run_from_eq row30597Orientation.signs 32 1 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371 box30597_15_gram101_run64_eq (box30597_15_gram101_run96_eq)))

def box30597_15_gram101 : Tree 12 := .close 97 0x71545473736043b973a8a3b65376b493b4a2a76263b1a4714371b361a6b0b2a063705370b1603160a3203120321043b973a8a3b6a785b493b073b1a263b1b4714371b761b361b261a6b0637032707360b1603160a3203120321085ba43b973a8b09363b1b871b471b861b761b361637032703160a320321073a890b781a7b57681a542759764b4a2b1a2b0a263b164715471b761b261b061a751327081603160a32073a885a7b1a2a762715261527052605263b1a251a051a62150213160a3203210
private theorem box30597_15_gram101_checked : box30597_15_gram101.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram101_run (by decide +kernel)

def box30597_15_gram99 : Tree 12 := .split 40 0x73a863b132703160a320321073a863b13160a320321063b1316063b1316063b1316063b16370316073a863b13160a32063b1316063b1316063b1b3706370327073a8b761a320b1a2b0a2a751a251a051 1 2 (118806054341034) box30597_15_gram100 box30597_15_gram101
private theorem box30597_15_gram99_checked : box30597_15_gram99.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram99_run box30597_15_gram99_left_eq box30597_15_gram99_right_eq box30597_15_gram100_checked box30597_15_gram101_checked

private def box30597_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram98_right.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_15_gram102_run0 : Option (Grid 12) := box30597_15_gram102_run0Rows.map Grid.ofRows
private theorem box30597_15_gram102_run0_eq : (box30597_15_gram98_right.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_15_gram102_run0 := by decide +kernel

private theorem box30597_15_gram102_run : box30597_15_gram98_right.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_15_gram102_run0 :=
  box30597_15_gram102_run0_eq

private def box30597_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram102_run0 0 0 1 2 (118806054341034) false).map Grid.toRows)
private def box30597_15_gram102_left : Option (Grid 12) := box30597_15_gram102_leftRows.map Grid.ofRows
private theorem box30597_15_gram102_left_eq : splitChild? row30597Orientation.signs box30597_15_gram102_run0 0 0 1 2 (118806054341034) false = box30597_15_gram102_left := by decide +kernel

private def box30597_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram102_run0 0 0 1 2 (118806054341034) true).map Grid.toRows)
private def box30597_15_gram102_right : Option (Grid 12) := box30597_15_gram102_rightRows.map Grid.ofRows
private theorem box30597_15_gram102_right_eq : splitChild? row30597Orientation.signs box30597_15_gram102_run0 0 0 1 2 (118806054341034) true = box30597_15_gram102_right := by decide +kernel

private def box30597_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram102_left.bind (run row30597Orientation.signs 32 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a7857385438584757354b093b4a263b1a471b37053703270b560973043b990b785a7a7857385b093b4a2b370537085a7a7857385a471b761537073a890b785a7a78585a7a78585a7a78585ba92749764b871b861a32081a7b576407681a564754275b1a2b0a25471b761b261a7513270816085a7b1a2a7627152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_15_gram103_run0 : Option (Grid 12) := box30597_15_gram103_run0Rows.map Grid.ofRows
private theorem box30597_15_gram103_run0_eq : (box30597_15_gram102_left.bind (run row30597Orientation.signs 32 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a7857385438584757354b093b4a263b1a471b37053703270b560973043b990b785a7a7857385b093b4a2b370537085a7a7857385a471b761537073a890b785a7a78585a7a78585a7a78585ba92749764b871b861a32081a7b576407681a564754275b1a2b0a25471b761b261a7513270816085a7b1a2a7627152615270526052a251a051a6215021)) = box30597_15_gram103_run0 := by decide +kernel

private def box30597_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram103_run0.bind (run row30597Orientation.signs 32 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a7857385438584757354b093b4a263b1a471b37053703270b560973043b990b785a7a7857385b093b4a2b370537085a7a7857385a471b761537073a890b785a7a78585a7a78585a7))).map Grid.toRows)
private def box30597_15_gram103_run32 : Option (Grid 12) := box30597_15_gram103_run32Rows.map Grid.ofRows
private theorem box30597_15_gram103_run32_eq : (box30597_15_gram103_run0.bind (run row30597Orientation.signs 32 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a7857385438584757354b093b4a263b1a471b37053703270b560973043b990b785a7a7857385b093b4a2b370537085a7a7857385a471b761537073a890b785a7a78585a7a78585a7)) = box30597_15_gram103_run32 := by decide +kernel

private def box30597_15_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram103_run32.bind (run row30597Orientation.signs 32 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a785738543858475))).map Grid.toRows)
private def box30597_15_gram103_run64 : Option (Grid 12) := box30597_15_gram103_run64Rows.map Grid.ofRows
private theorem box30597_15_gram103_run64_eq : (box30597_15_gram103_run32.bind (run row30597Orientation.signs 32 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a785738543858475)) = box30597_15_gram103_run64 := by decide +kernel

private def box30597_15_gram103_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram103_run64.bind (run row30597Orientation.signs 32 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2))).map Grid.toRows)
private def box30597_15_gram103_run96 : Option (Grid 12) := box30597_15_gram103_run96Rows.map Grid.ofRows
private theorem box30597_15_gram103_run96_eq : (box30597_15_gram103_run64.bind (run row30597Orientation.signs 32 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2)) = box30597_15_gram103_run96 := by decide +kernel

private def box30597_15_gram103_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram103_run96.bind (run row30597Orientation.signs 9 0x43b985a7a78573854385847592b491743174))).map Grid.toRows)
private def box30597_15_gram103_run128 : Option (Grid 12) := box30597_15_gram103_run128Rows.map Grid.ofRows
private theorem box30597_15_gram103_run128_eq : (box30597_15_gram103_run96.bind (run row30597Orientation.signs 9 0x43b985a7a78573854385847592b491743174)) = box30597_15_gram103_run128 := by decide +kernel

private theorem box30597_15_gram103_run : box30597_15_gram102_left.bind (run row30597Orientation.signs 137 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a7857385438584757354b093b4a263b1a471b37053703270b560973043b990b785a7a7857385b093b4a2b370537085a7a7857385a471b761537073a890b785a7a78585a7a78585a7a78585ba92749764b871b861a32081a7b576407681a564754275b1a2b0a25471b761b261a7513270816085a7b1a2a7627152615270526052a251a051a6215021) = box30597_15_gram103_run128 :=
  run_from_eq row30597Orientation.signs 32 105 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a7857385438584757354b093b4a263b1a471b37053703270b560973043b990b785a7a7857385b093b4a2b370537085a7a7857385a471b761537073a890b785a7a78585a7a78585a7a78585ba92749764b871b861a32081a7b576407681a564754275b1a2b0a25471b761b261a7513270816085a7b1a2a7627152615270526052a251a051a6215021 box30597_15_gram103_run0_eq (run_from_eq row30597Orientation.signs 32 73 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a7857385438584757354b093b4a263b1a471b37053703270b560973043b990b785a7a7857385b093b4a2b370537085a7a7857385a471b761537073a890b785a7a78585a7a78585a7 box30597_15_gram103_run32_eq (run_from_eq row30597Orientation.signs 32 41 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a785738543858475 box30597_15_gram103_run64_eq (run_from_eq row30597Orientation.signs 32 9 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2 box30597_15_gram103_run96_eq (box30597_15_gram103_run128_eq))))

private def box30597_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram103_run128 0 0 1 10 (205850454848372) false).map Grid.toRows)
private def box30597_15_gram103_left : Option (Grid 12) := box30597_15_gram103_leftRows.map Grid.ofRows
private theorem box30597_15_gram103_left_eq : splitChild? row30597Orientation.signs box30597_15_gram103_run128 0 0 1 10 (205850454848372) false = box30597_15_gram103_left := by decide +kernel

private def box30597_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram103_run128 0 0 1 10 (205850454848372) true).map Grid.toRows)
private def box30597_15_gram103_right : Option (Grid 12) := box30597_15_gram103_rightRows.map Grid.ofRows
private theorem box30597_15_gram103_right_eq : splitChild? row30597Orientation.signs box30597_15_gram103_run128 0 0 1 10 (205850454848372) true = box30597_15_gram103_right := by decide +kernel

private def box30597_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram103_left.bind (run row30597Orientation.signs 13 0x321032baa3b631b663b4b394b4a2b1a2b492a471a251a3706370))).map Grid.toRows)
private def box30597_15_gram104_run0 : Option (Grid 12) := box30597_15_gram104_run0Rows.map Grid.ofRows
private theorem box30597_15_gram104_run0_eq : (box30597_15_gram103_left.bind (run row30597Orientation.signs 13 0x321032baa3b631b663b4b394b4a2b1a2b492a471a251a3706370)) = box30597_15_gram104_run0 := by decide +kernel

private theorem box30597_15_gram104_run : box30597_15_gram103_left.bind (run row30597Orientation.signs 13 0x321032baa3b631b663b4b394b4a2b1a2b492a471a251a3706370) = box30597_15_gram104_run0 :=
  box30597_15_gram104_run0_eq

def box30597_15_gram104 : Tree 12 := .close 13 0x321032baa3b631b663b4b394b4a2b1a2b492a471a251a3706370
private theorem box30597_15_gram104_checked : box30597_15_gram104.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram104_run (by decide +kernel)

private def box30597_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram103_right.bind (run row30597Orientation.signs 32 0xb1949174b4939743b4a2b1a2a471b361b26173416370312063ba32ba43b973a843a8a3b691b6a785a6758475b394b1748453b4a2b1a2b49263b1a471b261a751a451a2519631a621b370a370637053703270b760b1603120))).map Grid.toRows)
private def box30597_15_gram105_run0 : Option (Grid 12) := box30597_15_gram105_run0Rows.map Grid.ofRows
private theorem box30597_15_gram105_run0_eq : (box30597_15_gram103_right.bind (run row30597Orientation.signs 32 0xb1949174b4939743b4a2b1a2a471b361b26173416370312063ba32ba43b973a843a8a3b691b6a785a6758475b394b1748453b4a2b1a2b49263b1a471b261a751a451a2519631a621b370a370637053703270b760b1603120)) = box30597_15_gram105_run0 := by decide +kernel

private def box30597_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram105_run0.bind (run row30597Orientation.signs 12 0xb1949174b4939743b4a2b1a2a471b361b261734163703120))).map Grid.toRows)
private def box30597_15_gram105_run32 : Option (Grid 12) := box30597_15_gram105_run32Rows.map Grid.ofRows
private theorem box30597_15_gram105_run32_eq : (box30597_15_gram105_run0.bind (run row30597Orientation.signs 12 0xb1949174b4939743b4a2b1a2a471b361b261734163703120)) = box30597_15_gram105_run32 := by decide +kernel

private theorem box30597_15_gram105_run : box30597_15_gram103_right.bind (run row30597Orientation.signs 44 0xb1949174b4939743b4a2b1a2a471b361b26173416370312063ba32ba43b973a843a8a3b691b6a785a6758475b394b1748453b4a2b1a2b49263b1a471b261a751a451a2519631a621b370a370637053703270b760b1603120) = box30597_15_gram105_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0xb1949174b4939743b4a2b1a2a471b361b26173416370312063ba32ba43b973a843a8a3b691b6a785a6758475b394b1748453b4a2b1a2b49263b1a471b261a751a451a2519631a621b370a370637053703270b760b1603120 box30597_15_gram105_run0_eq (box30597_15_gram105_run32_eq)

def box30597_15_gram105 : Tree 12 := .close 44 0xb1949174b4939743b4a2b1a2a471b361b26173416370312063ba32ba43b973a843a8a3b691b6a785a6758475b394b1748453b4a2b1a2b49263b1a471b261a751a451a2519631a621b370a370637053703270b760b1603120
private theorem box30597_15_gram105_checked : box30597_15_gram105.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram105_run (by decide +kernel)

def box30597_15_gram103 : Tree 12 := .split 137 0x43b985a7a78573854385847592b4917431747354b493b09397538453954392439043b4a2a471b37053703270923043b995b785a7b5a6a78573854385a675847597b47354b493b0739753845395439043b4a2a471b3705370327043b995b785a7b5a6a78573854385a67584757354b493b0738453b4a29542a471b261b3705370923043b995b792b785a7a7857385438584757354b093b4a263b1a471b37053703270b560973043b990b785a7a7857385b093b4a2b370537085a7a7857385a471b761537073a890b785a7a78585a7a78585a7a78585ba92749764b871b861a32081a7b576407681a564754275b1a2b0a25471b761b261a7513270816085a7b1a2a7627152615270526052a251a051a6215021 1 10 (205850454848372) box30597_15_gram104 box30597_15_gram105
private theorem box30597_15_gram103_checked : box30597_15_gram103.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram103_run box30597_15_gram103_left_eq box30597_15_gram103_right_eq box30597_15_gram104_checked box30597_15_gram105_checked

private def box30597_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram102_right.bind (run row30597Orientation.signs 32 0xa1858175857185a781a571a5a785817585a7a78585a7a78585bab576b861b761867081a780a7a75180518160b1a2a7627152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_15_gram106_run0 : Option (Grid 12) := box30597_15_gram106_run0Rows.map Grid.ofRows
private theorem box30597_15_gram106_run0_eq : (box30597_15_gram102_right.bind (run row30597Orientation.signs 32 0xa1858175857185a781a571a5a785817585a7a78585a7a78585bab576b861b761867081a780a7a75180518160b1a2a7627152615270526052a251a051a6215021)) = box30597_15_gram106_run0 := by decide +kernel

private theorem box30597_15_gram106_run : box30597_15_gram102_right.bind (run row30597Orientation.signs 32 0xa1858175857185a781a571a5a785817585a7a78585a7a78585bab576b861b761867081a780a7a75180518160b1a2a7627152615270526052a251a051a6215021) = box30597_15_gram106_run0 :=
  box30597_15_gram106_run0_eq

def box30597_15_gram106 : Tree 12 := .close 32 0xa1858175857185a781a571a5a785817585a7a78585a7a78585bab576b861b761867081a780a7a75180518160b1a2a7627152615270526052a251a051a6215021
private theorem box30597_15_gram106_checked : box30597_15_gram106.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram106_run (by decide +kernel)

def box30597_15_gram102 : Tree 12 := .split 3 0x81a585a7a751 1 2 (118806054341034) box30597_15_gram103 box30597_15_gram106
private theorem box30597_15_gram102_checked : box30597_15_gram102.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram102_run box30597_15_gram102_left_eq box30597_15_gram102_right_eq box30597_15_gram103_checked box30597_15_gram106_checked

def box30597_15_gram98 : Tree 12 := .split 11 0x31206475547132706410407571526152705260525021 1 10 (202002052047305) box30597_15_gram99 box30597_15_gram102
private theorem box30597_15_gram98_checked : box30597_15_gram98.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram98_run box30597_15_gram98_left_eq box30597_15_gram98_right_eq box30597_15_gram99_checked box30597_15_gram102_checked

private def box30597_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram97_right.bind (run row30597Orientation.signs 11 0x816081a585a780a7a7517152615270526052a0515021))).map Grid.toRows)
private def box30597_15_gram107_run0 : Option (Grid 12) := box30597_15_gram107_run0Rows.map Grid.ofRows
private theorem box30597_15_gram107_run0_eq : (box30597_15_gram97_right.bind (run row30597Orientation.signs 11 0x816081a585a780a7a7517152615270526052a0515021)) = box30597_15_gram107_run0 := by decide +kernel

private theorem box30597_15_gram107_run : box30597_15_gram97_right.bind (run row30597Orientation.signs 11 0x816081a585a780a7a7517152615270526052a0515021) = box30597_15_gram107_run0 :=
  box30597_15_gram107_run0_eq

private def box30597_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram107_run0 0 0 1 10 (202002052047305) false).map Grid.toRows)
private def box30597_15_gram107_left : Option (Grid 12) := box30597_15_gram107_leftRows.map Grid.ofRows
private theorem box30597_15_gram107_left_eq : splitChild? row30597Orientation.signs box30597_15_gram107_run0 0 0 1 10 (202002052047305) false = box30597_15_gram107_left := by decide +kernel

private def box30597_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram107_run0 0 0 1 10 (202002052047305) true).map Grid.toRows)
private def box30597_15_gram107_right : Option (Grid 12) := box30597_15_gram107_rightRows.map Grid.ofRows
private theorem box30597_15_gram107_right_eq : splitChild? row30597Orientation.signs box30597_15_gram107_run0 0 0 1 10 (202002052047305) true = box30597_15_gram107_right := by decide +kernel

private def box30597_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram107_left.bind (run row30597Orientation.signs 32 0x71a881a781a5a1758571a75185a781a571a5a7858175a75185a771a5a785a75185a771a5a78585a7a78585a7a78585a7a78585bab86181a781a5a785867185ba81a781a5a785b86185ba81a7b57681a5b861b761816085a780a7b1a2a751a251a051))).map Grid.toRows)
private def box30597_15_gram108_run0 : Option (Grid 12) := box30597_15_gram108_run0Rows.map Grid.ofRows
private theorem box30597_15_gram108_run0_eq : (box30597_15_gram107_left.bind (run row30597Orientation.signs 32 0x71a881a781a5a1758571a75185a781a571a5a7858175a75185a771a5a785a75185a771a5a78585a7a78585a7a78585a7a78585bab86181a781a5a785867185ba81a781a5a785b86185ba81a7b57681a5b861b761816085a780a7b1a2a751a251a051)) = box30597_15_gram108_run0 := by decide +kernel

private def box30597_15_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram108_run0.bind (run row30597Orientation.signs 17 0x71a881a781a5a1758571a75185a781a571a5a7858175a75185a771a5a785a75185a7))).map Grid.toRows)
private def box30597_15_gram108_run32 : Option (Grid 12) := box30597_15_gram108_run32Rows.map Grid.ofRows
private theorem box30597_15_gram108_run32_eq : (box30597_15_gram108_run0.bind (run row30597Orientation.signs 17 0x71a881a781a5a1758571a75185a781a571a5a7858175a75185a771a5a785a75185a7)) = box30597_15_gram108_run32 := by decide +kernel

private theorem box30597_15_gram108_run : box30597_15_gram107_left.bind (run row30597Orientation.signs 49 0x71a881a781a5a1758571a75185a781a571a5a7858175a75185a771a5a785a75185a771a5a78585a7a78585a7a78585a7a78585bab86181a781a5a785867185ba81a781a5a785b86185ba81a7b57681a5b861b761816085a780a7b1a2a751a251a051) = box30597_15_gram108_run32 :=
  run_from_eq row30597Orientation.signs 32 17 0x71a881a781a5a1758571a75185a781a571a5a7858175a75185a771a5a785a75185a771a5a78585a7a78585a7a78585a7a78585bab86181a781a5a785867185ba81a781a5a785b86185ba81a7b57681a5b861b761816085a780a7b1a2a751a251a051 box30597_15_gram108_run0_eq (box30597_15_gram108_run32_eq)

private def box30597_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram108_run32 0 0 1 2 (130866126789909) false).map Grid.toRows)
private def box30597_15_gram108_left : Option (Grid 12) := box30597_15_gram108_leftRows.map Grid.ofRows
private theorem box30597_15_gram108_left_eq : splitChild? row30597Orientation.signs box30597_15_gram108_run32 0 0 1 2 (130866126789909) false = box30597_15_gram108_left := by decide +kernel

private def box30597_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram108_run32 0 0 1 2 (130866126789909) true).map Grid.toRows)
private def box30597_15_gram108_right : Option (Grid 12) := box30597_15_gram108_rightRows.map Grid.ofRows
private theorem box30597_15_gram108_right_eq : splitChild? row30597Orientation.signs box30597_15_gram108_run32 0 0 1 2 (130866126789909) true = box30597_15_gram108_right := by decide +kernel

private def box30597_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram108_left.bind (run row30597Orientation.signs 3 0xa1757152a781))).map Grid.toRows)
private def box30597_15_gram109_run0 : Option (Grid 12) := box30597_15_gram109_run0Rows.map Grid.ofRows
private theorem box30597_15_gram109_run0_eq : (box30597_15_gram108_left.bind (run row30597Orientation.signs 3 0xa1757152a781)) = box30597_15_gram109_run0 := by decide +kernel

private theorem box30597_15_gram109_run : box30597_15_gram108_left.bind (run row30597Orientation.signs 3 0xa1757152a781) = box30597_15_gram109_run0 :=
  box30597_15_gram109_run0_eq

def box30597_15_gram109 : Tree 12 := .close 3 0xa1757152a781
private theorem box30597_15_gram109_checked : box30597_15_gram109.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram109_run (by decide +kernel)

private def box30597_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram108_right.bind (run row30597Orientation.signs 1 0x7021))).map Grid.toRows)
private def box30597_15_gram110_run0 : Option (Grid 12) := box30597_15_gram110_run0Rows.map Grid.ofRows
private theorem box30597_15_gram110_run0_eq : (box30597_15_gram108_right.bind (run row30597Orientation.signs 1 0x7021)) = box30597_15_gram110_run0 := by decide +kernel

private theorem box30597_15_gram110_run : box30597_15_gram108_right.bind (run row30597Orientation.signs 1 0x7021) = box30597_15_gram110_run0 :=
  box30597_15_gram110_run0_eq

def box30597_15_gram110 : Tree 12 := .close 1 0x7021
private theorem box30597_15_gram110_checked : box30597_15_gram110.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram110_run (by decide +kernel)

def box30597_15_gram108 : Tree 12 := .split 49 0x71a881a781a5a1758571a75185a781a571a5a7858175a75185a771a5a785a75185a771a5a78585a7a78585a7a78585a7a78585bab86181a781a5a785867185ba81a781a5a785b86185ba81a7b57681a5b861b761816085a780a7b1a2a751a251a051 1 2 (130866126789909) box30597_15_gram109 box30597_15_gram110
private theorem box30597_15_gram108_checked : box30597_15_gram108.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram108_run box30597_15_gram108_left_eq box30597_15_gram108_right_eq box30597_15_gram109_checked box30597_15_gram110_checked

private def box30597_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram107_right.bind (run row30597Orientation.signs 20 0xa1858175857185a781a781a571a5a78585a7a78585a7a78585a181a781a5a78585a181a781a5a751))).map Grid.toRows)
private def box30597_15_gram111_run0 : Option (Grid 12) := box30597_15_gram111_run0Rows.map Grid.ofRows
private theorem box30597_15_gram111_run0_eq : (box30597_15_gram107_right.bind (run row30597Orientation.signs 20 0xa1858175857185a781a781a571a5a78585a7a78585a7a78585a181a781a5a78585a181a781a5a751)) = box30597_15_gram111_run0 := by decide +kernel

private theorem box30597_15_gram111_run : box30597_15_gram107_right.bind (run row30597Orientation.signs 20 0xa1858175857185a781a781a571a5a78585a7a78585a7a78585a181a781a5a78585a181a781a5a751) = box30597_15_gram111_run0 :=
  box30597_15_gram111_run0_eq

def box30597_15_gram111 : Tree 12 := .close 20 0xa1858175857185a781a781a571a5a78585a7a78585a7a78585a181a781a5a78585a181a781a5a751
private theorem box30597_15_gram111_checked : box30597_15_gram111.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram111_run (by decide +kernel)

def box30597_15_gram107 : Tree 12 := .split 11 0x816081a585a780a7a7517152615270526052a0515021 1 10 (202002052047305) box30597_15_gram108 box30597_15_gram111
private theorem box30597_15_gram107_checked : box30597_15_gram107.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram107_run box30597_15_gram107_left_eq box30597_15_gram107_right_eq box30597_15_gram108_checked box30597_15_gram111_checked

def box30597_15_gram97 : Tree 12 := .split 1 0xa451 1 2 (125563395837799) box30597_15_gram98 box30597_15_gram107
theorem box30597_15_gram97_checked : box30597_15_gram97.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram97_run box30597_15_gram97_left_eq box30597_15_gram97_right_eq box30597_15_gram98_checked box30597_15_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
