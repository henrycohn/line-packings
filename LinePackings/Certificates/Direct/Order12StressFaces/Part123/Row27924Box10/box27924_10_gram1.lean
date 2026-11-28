module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds

/-! # Gram checks for row 27924 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram0_left.bind (run row27924Orientation.signs 9 0x321021303210502121303210213082713271))).map Grid.toRows)
private def box27924_10_gram1_run0 : Option (Grid 12) := box27924_10_gram1_run0Rows.map Grid.ofRows
private theorem box27924_10_gram1_run0_eq : (box27924_10_gram0_left.bind (run row27924Orientation.signs 9 0x321021303210502121303210213082713271)) = box27924_10_gram1_run0 := by decide +kernel

private theorem box27924_10_gram1_run : box27924_10_gram0_left.bind (run row27924Orientation.signs 9 0x321021303210502121303210213082713271) = box27924_10_gram1_run0 :=
  box27924_10_gram1_run0_eq

private def box27924_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram1_run0 0 0 3 7 (82048064533306) false).map Grid.toRows)
private def box27924_10_gram1_left : Option (Grid 12) := box27924_10_gram1_leftRows.map Grid.ofRows
private theorem box27924_10_gram1_left_eq : splitChild? row27924Orientation.signs box27924_10_gram1_run0 0 0 3 7 (82048064533306) false = box27924_10_gram1_left := by decide +kernel

private def box27924_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram1_run0 0 0 3 7 (82048064533306) true).map Grid.toRows)
private def box27924_10_gram1_right : Option (Grid 12) := box27924_10_gram1_rightRows.map Grid.ofRows
private theorem box27924_10_gram1_right_eq : splitChild? row27924Orientation.signs box27924_10_gram1_run0 0 0 3 7 (82048064533306) true = box27924_10_gram1_right := by decide +kernel

private theorem box27924_10_gram2_run : box27924_10_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_10_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_10_gram1_left

private def box27924_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram1_left 0 0 1 7 (-150201738871114) false).map Grid.toRows)
private def box27924_10_gram2_left : Option (Grid 12) := box27924_10_gram2_leftRows.map Grid.ofRows
private theorem box27924_10_gram2_left_eq : splitChild? row27924Orientation.signs box27924_10_gram1_left 0 0 1 7 (-150201738871114) false = box27924_10_gram2_left := by decide +kernel

private def box27924_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram1_left 0 0 1 7 (-150201738871114) true).map Grid.toRows)
private def box27924_10_gram2_right : Option (Grid 12) := box27924_10_gram2_rightRows.map Grid.ofRows
private theorem box27924_10_gram2_right_eq : splitChild? row27924Orientation.signs box27924_10_gram1_left 0 0 1 7 (-150201738871114) true = box27924_10_gram2_right := by decide +kernel

private def box27924_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_10_gram3_run0 : Option (Grid 12) := box27924_10_gram3_run0Rows.map Grid.ofRows
private theorem box27924_10_gram3_run0_eq : (box27924_10_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_10_gram3_run0 := by decide +kernel

private theorem box27924_10_gram3_run : box27924_10_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_10_gram3_run0 :=
  box27924_10_gram3_run0_eq

def box27924_10_gram3 : Tree 12 := .close 3 0x321021733271
private theorem box27924_10_gram3_checked : box27924_10_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram3_run (by decide +kernel)

private def box27924_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram2_right.bind (run row27924Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27924_10_gram4_run0 : Option (Grid 12) := box27924_10_gram4_run0Rows.map Grid.ofRows
private theorem box27924_10_gram4_run0_eq : (box27924_10_gram2_right.bind (run row27924Orientation.signs 2 0x85415471)) = box27924_10_gram4_run0 := by decide +kernel

private theorem box27924_10_gram4_run : box27924_10_gram2_right.bind (run row27924Orientation.signs 2 0x85415471) = box27924_10_gram4_run0 :=
  box27924_10_gram4_run0_eq

private def box27924_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram4_run0 0 0 3 7 (53226891698778) false).map Grid.toRows)
private def box27924_10_gram4_left : Option (Grid 12) := box27924_10_gram4_leftRows.map Grid.ofRows
private theorem box27924_10_gram4_left_eq : splitChild? row27924Orientation.signs box27924_10_gram4_run0 0 0 3 7 (53226891698778) false = box27924_10_gram4_left := by decide +kernel

private def box27924_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram4_run0 0 0 3 7 (53226891698778) true).map Grid.toRows)
private def box27924_10_gram4_right : Option (Grid 12) := box27924_10_gram4_rightRows.map Grid.ofRows
private theorem box27924_10_gram4_right_eq : splitChild? row27924Orientation.signs box27924_10_gram4_run0 0 0 3 7 (53226891698778) true = box27924_10_gram4_right := by decide +kernel

private def box27924_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram4_left.bind (run row27924Orientation.signs 2 0x43509783))).map Grid.toRows)
private def box27924_10_gram5_run0 : Option (Grid 12) := box27924_10_gram5_run0Rows.map Grid.ofRows
private theorem box27924_10_gram5_run0_eq : (box27924_10_gram4_left.bind (run row27924Orientation.signs 2 0x43509783)) = box27924_10_gram5_run0 := by decide +kernel

private theorem box27924_10_gram5_run : box27924_10_gram4_left.bind (run row27924Orientation.signs 2 0x43509783) = box27924_10_gram5_run0 :=
  box27924_10_gram5_run0_eq

private def box27924_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram5_run0 0 0 1 7 (-131683731639471) false).map Grid.toRows)
private def box27924_10_gram5_left : Option (Grid 12) := box27924_10_gram5_leftRows.map Grid.ofRows
private theorem box27924_10_gram5_left_eq : splitChild? row27924Orientation.signs box27924_10_gram5_run0 0 0 1 7 (-131683731639471) false = box27924_10_gram5_left := by decide +kernel

private def box27924_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram5_run0 0 0 1 7 (-131683731639471) true).map Grid.toRows)
private def box27924_10_gram5_right : Option (Grid 12) := box27924_10_gram5_rightRows.map Grid.ofRows
private theorem box27924_10_gram5_right_eq : splitChild? row27924Orientation.signs box27924_10_gram5_run0 0 0 1 7 (-131683731639471) true = box27924_10_gram5_right := by decide +kernel

private def box27924_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram5_left.bind (run row27924Orientation.signs 32 0x42a5a265426565b365a2a56264526352a542a28164a8a18686a563a5a365a265a58465b3a56263526152a28186218521532165b36352615265b3527365b286727652635253212130632032105273b253605250414231403153212130431032105273532143502130321042514051a5418541403150214350213032102173507354714371827132717031))).map Grid.toRows)
private def box27924_10_gram6_run0 : Option (Grid 12) := box27924_10_gram6_run0Rows.map Grid.ofRows
private theorem box27924_10_gram6_run0_eq : (box27924_10_gram5_left.bind (run row27924Orientation.signs 32 0x42a5a265426565b365a2a56264526352a542a28164a8a18686a563a5a365a265a58465b3a56263526152a28186218521532165b36352615265b3527365b286727652635253212130632032105273b253605250414231403153212130431032105273532143502130321042514051a5418541403150214350213032102173507354714371827132717031)) = box27924_10_gram6_run0 := by decide +kernel

private def box27924_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram6_run0.bind (run row27924Orientation.signs 32 0x42a5a265426565b365a2a56264526352a542a28164a8a18686a563a5a365a265a58465b3a56263526152a28186218521532165b36352615265b3527365b2867276526352532121306320))).map Grid.toRows)
private def box27924_10_gram6_run32 : Option (Grid 12) := box27924_10_gram6_run32Rows.map Grid.ofRows
private theorem box27924_10_gram6_run32_eq : (box27924_10_gram6_run0.bind (run row27924Orientation.signs 32 0x42a5a265426565b365a2a56264526352a542a28164a8a18686a563a5a365a265a58465b3a56263526152a28186218521532165b36352615265b3527365b2867276526352532121306320)) = box27924_10_gram6_run32 := by decide +kernel

private def box27924_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram6_run32.bind (run row27924Orientation.signs 5 0x42a5a265426565b365a2))).map Grid.toRows)
private def box27924_10_gram6_run64 : Option (Grid 12) := box27924_10_gram6_run64Rows.map Grid.ofRows
private theorem box27924_10_gram6_run64_eq : (box27924_10_gram6_run32.bind (run row27924Orientation.signs 5 0x42a5a265426565b365a2)) = box27924_10_gram6_run64 := by decide +kernel

private theorem box27924_10_gram6_run : box27924_10_gram5_left.bind (run row27924Orientation.signs 69 0x42a5a265426565b365a2a56264526352a542a28164a8a18686a563a5a365a265a58465b3a56263526152a28186218521532165b36352615265b3527365b286727652635253212130632032105273b253605250414231403153212130431032105273532143502130321042514051a5418541403150214350213032102173507354714371827132717031) = box27924_10_gram6_run64 :=
  run_from_eq row27924Orientation.signs 32 37 0x42a5a265426565b365a2a56264526352a542a28164a8a18686a563a5a365a265a58465b3a56263526152a28186218521532165b36352615265b3527365b286727652635253212130632032105273b253605250414231403153212130431032105273532143502130321042514051a5418541403150214350213032102173507354714371827132717031 box27924_10_gram6_run0_eq (run_from_eq row27924Orientation.signs 32 5 0x42a5a265426565b365a2a56264526352a542a28164a8a18686a563a5a365a265a58465b3a56263526152a28186218521532165b36352615265b3527365b2867276526352532121306320 box27924_10_gram6_run32_eq (box27924_10_gram6_run64_eq))

def box27924_10_gram6 : Tree 12 := .close 69 0x42a5a265426565b365a2a56264526352a542a28164a8a18686a563a5a365a265a58465b3a56263526152a28186218521532165b36352615265b3527365b286727652635253212130632032105273b253605250414231403153212130431032105273532143502130321042514051a5418541403150214350213032102173507354714371827132717031
private theorem box27924_10_gram6_checked : box27924_10_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram6_run (by decide +kernel)

private def box27924_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram5_right.bind (run row27924Orientation.signs 7 0xa54185415341a041403154714371))).map Grid.toRows)
private def box27924_10_gram7_run0 : Option (Grid 12) := box27924_10_gram7_run0Rows.map Grid.ofRows
private theorem box27924_10_gram7_run0_eq : (box27924_10_gram5_right.bind (run row27924Orientation.signs 7 0xa54185415341a041403154714371)) = box27924_10_gram7_run0 := by decide +kernel

private theorem box27924_10_gram7_run : box27924_10_gram5_right.bind (run row27924Orientation.signs 7 0xa54185415341a041403154714371) = box27924_10_gram7_run0 :=
  box27924_10_gram7_run0_eq

private def box27924_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram7_run0 0 0 3 7 (38816305281514) false).map Grid.toRows)
private def box27924_10_gram7_left : Option (Grid 12) := box27924_10_gram7_leftRows.map Grid.ofRows
private theorem box27924_10_gram7_left_eq : splitChild? row27924Orientation.signs box27924_10_gram7_run0 0 0 3 7 (38816305281514) false = box27924_10_gram7_left := by decide +kernel

private def box27924_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram7_run0 0 0 3 7 (38816305281514) true).map Grid.toRows)
private def box27924_10_gram7_right : Option (Grid 12) := box27924_10_gram7_rightRows.map Grid.ofRows
private theorem box27924_10_gram7_right_eq : splitChild? row27924Orientation.signs box27924_10_gram7_run0 0 0 3 7 (38816305281514) true = box27924_10_gram7_right := by decide +kernel

private def box27924_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram7_left.bind (run row27924Orientation.signs 16 0xb397b75360525341b397437552735073b7539153534192879783957343717031))).map Grid.toRows)
private def box27924_10_gram8_run0 : Option (Grid 12) := box27924_10_gram8_run0Rows.map Grid.ofRows
private theorem box27924_10_gram8_run0_eq : (box27924_10_gram7_left.bind (run row27924Orientation.signs 16 0xb397b75360525341b397437552735073b7539153534192879783957343717031)) = box27924_10_gram8_run0 := by decide +kernel

private theorem box27924_10_gram8_run : box27924_10_gram7_left.bind (run row27924Orientation.signs 16 0xb397b75360525341b397437552735073b7539153534192879783957343717031) = box27924_10_gram8_run0 :=
  box27924_10_gram8_run0_eq

private def box27924_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram8_run0 0 0 1 7 (-122424728023650) false).map Grid.toRows)
private def box27924_10_gram8_left : Option (Grid 12) := box27924_10_gram8_leftRows.map Grid.ofRows
private theorem box27924_10_gram8_left_eq : splitChild? row27924Orientation.signs box27924_10_gram8_run0 0 0 1 7 (-122424728023650) false = box27924_10_gram8_left := by decide +kernel

private def box27924_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram8_run0 0 0 1 7 (-122424728023650) true).map Grid.toRows)
private def box27924_10_gram8_right : Option (Grid 12) := box27924_10_gram8_rightRows.map Grid.ofRows
private theorem box27924_10_gram8_right_eq : splitChild? row27924Orientation.signs box27924_10_gram8_run0 0 0 1 7 (-122424728023650) true = box27924_10_gram8_right := by decide +kernel

private def box27924_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram8_left.bind (run row27924Orientation.signs 32 0xa174a793a392a192a352913292a1a26565b392735273a5626352a2813210b39765b35273635221303210a58465b385735273b75365b285415341213063203210b273527391732173b2536352547143713271))).map Grid.toRows)
private def box27924_10_gram9_run0 : Option (Grid 12) := box27924_10_gram9_run0Rows.map Grid.ofRows
private theorem box27924_10_gram9_run0_eq : (box27924_10_gram8_left.bind (run row27924Orientation.signs 32 0xa174a793a392a192a352913292a1a26565b392735273a5626352a2813210b39765b35273635221303210a58465b385735273b75365b285415341213063203210b273527391732173b2536352547143713271)) = box27924_10_gram9_run0 := by decide +kernel

private def box27924_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram9_run0.bind (run row27924Orientation.signs 9 0xa174a793a392a192a352913292a1a26565b3))).map Grid.toRows)
private def box27924_10_gram9_run32 : Option (Grid 12) := box27924_10_gram9_run32Rows.map Grid.ofRows
private theorem box27924_10_gram9_run32_eq : (box27924_10_gram9_run0.bind (run row27924Orientation.signs 9 0xa174a793a392a192a352913292a1a26565b3)) = box27924_10_gram9_run32 := by decide +kernel

private theorem box27924_10_gram9_run : box27924_10_gram8_left.bind (run row27924Orientation.signs 41 0xa174a793a392a192a352913292a1a26565b392735273a5626352a2813210b39765b35273635221303210a58465b385735273b75365b285415341213063203210b273527391732173b2536352547143713271) = box27924_10_gram9_run32 :=
  run_from_eq row27924Orientation.signs 32 9 0xa174a793a392a192a352913292a1a26565b392735273a5626352a2813210b39765b35273635221303210a58465b385735273b75365b285415341213063203210b273527391732173b2536352547143713271 box27924_10_gram9_run0_eq (box27924_10_gram9_run32_eq)

def box27924_10_gram9 : Tree 12 := .close 41 0xa174a793a392a192a352913292a1a26565b392735273a5626352a2813210b39765b35273635221303210a58465b385735273b75365b285415341213063203210b273527391732173b2536352547143713271
private theorem box27924_10_gram9_checked : box27924_10_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram9_run (by decide +kernel)

private def box27924_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram8_right.bind (run row27924Orientation.signs 32 0x92a192302130321021a8a2b6ba84a174a793b873b273b753b453a192a352b451a5b9b397a2b64375b175ba84b8739573b273927352732173b753b453ba4353413270b475a3849173547143717031))).map Grid.toRows)
private def box27924_10_gram10_run0 : Option (Grid 12) := box27924_10_gram10_run0Rows.map Grid.ofRows
private theorem box27924_10_gram10_run0_eq : (box27924_10_gram8_right.bind (run row27924Orientation.signs 32 0x92a192302130321021a8a2b6ba84a174a793b873b273b753b453a192a352b451a5b9b397a2b64375b175ba84b8739573b273927352732173b753b453ba4353413270b475a3849173547143717031)) = box27924_10_gram10_run0 := by decide +kernel

private def box27924_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram10_run0.bind (run row27924Orientation.signs 7 0x92a192302130321021a8a2b6ba84))).map Grid.toRows)
private def box27924_10_gram10_run32 : Option (Grid 12) := box27924_10_gram10_run32Rows.map Grid.ofRows
private theorem box27924_10_gram10_run32_eq : (box27924_10_gram10_run0.bind (run row27924Orientation.signs 7 0x92a192302130321021a8a2b6ba84)) = box27924_10_gram10_run32 := by decide +kernel

private theorem box27924_10_gram10_run : box27924_10_gram8_right.bind (run row27924Orientation.signs 39 0x92a192302130321021a8a2b6ba84a174a793b873b273b753b453a192a352b451a5b9b397a2b64375b175ba84b8739573b273927352732173b753b453ba4353413270b475a3849173547143717031) = box27924_10_gram10_run32 :=
  run_from_eq row27924Orientation.signs 32 7 0x92a192302130321021a8a2b6ba84a174a793b873b273b753b453a192a352b451a5b9b397a2b64375b175ba84b8739573b273927352732173b753b453ba4353413270b475a3849173547143717031 box27924_10_gram10_run0_eq (box27924_10_gram10_run32_eq)

def box27924_10_gram10 : Tree 12 := .close 39 0x92a192302130321021a8a2b6ba84a174a793b873b273b753b453a192a352b451a5b9b397a2b64375b175ba84b8739573b273927352732173b753b453ba4353413270b475a3849173547143717031
private theorem box27924_10_gram10_checked : box27924_10_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram10_run (by decide +kernel)

def box27924_10_gram8 : Tree 12 := .split 16 0xb397b75360525341b397437552735073b7539153534192879783957343717031 1 7 (-122424728023650) box27924_10_gram9 box27924_10_gram10
private theorem box27924_10_gram8_checked : box27924_10_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram8_run box27924_10_gram8_left_eq box27924_10_gram8_right_eq box27924_10_gram9_checked box27924_10_gram10_checked

private def box27924_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram7_right.bind (run row27924Orientation.signs 32 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652a35263526052a28196215021ba9021303210b397a2b665b3b273927382735273b073b753a56263526152a281ba9021303210b397a08465b382735273b0738073b753705365b250212130632032108597b3979573b27391739073b753b2536052403121303210b3979175978392839573527321735073b7536352437132717031))).map Grid.toRows)
private def box27924_10_gram11_run0 : Option (Grid 12) := box27924_10_gram11_run0Rows.map Grid.ofRows
private theorem box27924_10_gram11_run0_eq : (box27924_10_gram7_right.bind (run row27924Orientation.signs 32 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652a35263526052a28196215021ba9021303210b397a2b665b3b273927382735273b073b753a56263526152a281ba9021303210b397a08465b382735273b0738073b753705365b250212130632032108597b3979573b27391739073b753b2536052403121303210b3979175978392839573527321735073b7536352437132717031)) = box27924_10_gram11_run0 := by decide +kernel

private def box27924_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram11_run0.bind (run row27924Orientation.signs 32 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652a35263526052a28196215021ba9021303210b397a2b665b3b273927382735273b073b753a56263526152a281ba9021303210b397a08465b382735273b0738073))).map Grid.toRows)
private def box27924_10_gram11_run32 : Option (Grid 12) := box27924_10_gram11_run32Rows.map Grid.ofRows
private theorem box27924_10_gram11_run32_eq : (box27924_10_gram11_run0.bind (run row27924Orientation.signs 32 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652a35263526052a28196215021ba9021303210b397a2b665b3b273927382735273b073b753a56263526152a281ba9021303210b397a08465b382735273b0738073)) = box27924_10_gram11_run32 := by decide +kernel

private def box27924_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram11_run32.bind (run row27924Orientation.signs 21 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652))).map Grid.toRows)
private def box27924_10_gram11_run64 : Option (Grid 12) := box27924_10_gram11_run64Rows.map Grid.ofRows
private theorem box27924_10_gram11_run64_eq : (box27924_10_gram11_run32.bind (run row27924Orientation.signs 21 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652)) = box27924_10_gram11_run64 := by decide +kernel

private theorem box27924_10_gram11_run : box27924_10_gram7_right.bind (run row27924Orientation.signs 85 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652a35263526052a28196215021ba9021303210b397a2b665b3b273927382735273b073b753a56263526152a281ba9021303210b397a08465b382735273b0738073b753705365b250212130632032108597b3979573b27391739073b753b2536052403121303210b3979175978392839573527321735073b7536352437132717031) = box27924_10_gram11_run64 :=
  run_from_eq row27924Orientation.signs 32 53 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652a35263526052a28196215021ba9021303210b397a2b665b3b273927382735273b073b753a56263526152a281ba9021303210b397a08465b382735273b0738073b753705365b250212130632032108597b3979573b27391739073b753b2536052403121303210b3979175978392839573527321735073b7536352437132717031 box27924_10_gram11_run0_eq (run_from_eq row27924Orientation.signs 32 21 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652a35263526052a28196215021ba9021303210b397a2b665b3b273927382735273b073b753a56263526152a281ba9021303210b397a08465b382735273b0738073 box27924_10_gram11_run32_eq (box27924_10_gram11_run64_eq))

def box27924_10_gram11 : Tree 12 := .close 85 0x50a4a584a054a562a0626052a2912190a54060a9a2b692b6b265a17465b3a793b27392735273a0629652a35263526052a28196215021ba9021303210b397a2b665b3b273927382735273b073b753a56263526152a281ba9021303210b397a08465b382735273b0738073b753705365b250212130632032108597b3979573b27391739073b753b2536052403121303210b3979175978392839573527321735073b7536352437132717031
private theorem box27924_10_gram11_checked : box27924_10_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram11_run (by decide +kernel)

def box27924_10_gram7 : Tree 12 := .split 7 0xa54185415341a041403154714371 3 7 (38816305281514) box27924_10_gram8 box27924_10_gram11
private theorem box27924_10_gram7_checked : box27924_10_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram7_run box27924_10_gram7_left_eq box27924_10_gram7_right_eq box27924_10_gram8_checked box27924_10_gram11_checked

def box27924_10_gram5 : Tree 12 := .split 2 0x43509783 1 7 (-131683731639471) box27924_10_gram6 box27924_10_gram7
private theorem box27924_10_gram5_checked : box27924_10_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram5_run box27924_10_gram5_left_eq box27924_10_gram5_right_eq box27924_10_gram6_checked box27924_10_gram7_checked

private def box27924_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram4_right.bind (run row27924Orientation.signs 32 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052653281325032a281a54185414031862173215321ba90435021306320612032105287a184a08485738273b073907380735073b75386726352615260528532813254714371b05170314031732153214350213032109783827352735073713273215321a021502121303210a2812130321076b9b17597832173b753437132717031))).map Grid.toRows)
private def box27924_10_gram12_run0 : Option (Grid 12) := box27924_10_gram12_run0Rows.map Grid.ofRows
private theorem box27924_10_gram12_run0_eq : (box27924_10_gram4_right.bind (run row27924Orientation.signs 32 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052653281325032a281a54185414031862173215321ba90435021306320612032105287a184a08485738273b073907380735073b75386726352615260528532813254714371b05170314031732153214350213032109783827352735073713273215321a021502121303210a2812130321076b9b17597832173b753437132717031)) = box27924_10_gram12_run0 := by decide +kernel

private def box27924_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram12_run0.bind (run row27924Orientation.signs 32 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052653281325032a281a54185414031862173215321ba90435021306320612032105287a184a08485738273b073907380735073b753867263526152605285328132))).map Grid.toRows)
private def box27924_10_gram12_run32 : Option (Grid 12) := box27924_10_gram12_run32Rows.map Grid.ofRows
private theorem box27924_10_gram12_run32_eq : (box27924_10_gram12_run0.bind (run row27924Orientation.signs 32 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052653281325032a281a54185414031862173215321ba90435021306320612032105287a184a08485738273b073907380735073b753867263526152605285328132)) = box27924_10_gram12_run32 := by decide +kernel

private def box27924_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram12_run32.bind (run row27924Orientation.signs 24 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052))).map Grid.toRows)
private def box27924_10_gram12_run64 : Option (Grid 12) := box27924_10_gram12_run64Rows.map Grid.ofRows
private theorem box27924_10_gram12_run64_eq : (box27924_10_gram12_run32.bind (run row27924Orientation.signs 24 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052)) = box27924_10_gram12_run64 := by decide +kernel

private theorem box27924_10_gram12_run : box27924_10_gram4_right.bind (run row27924Orientation.signs 88 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052653281325032a281a54185414031862173215321ba90435021306320612032105287a184a08485738273b073907380735073b75386726352615260528532813254714371b05170314031732153214350213032109783827352735073713273215321a021502121303210a2812130321076b9b17597832173b753437132717031) = box27924_10_gram12_run64 :=
  run_from_eq row27924Orientation.signs 32 56 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052653281325032a281a54185414031862173215321ba90435021306320612032105287a184a08485738273b073907380735073b75386726352615260528532813254714371b05170314031732153214350213032109783827352735073713273215321a021502121303210a2812130321076b9b17597832173b753437132717031 box27924_10_gram12_run0_eq (run_from_eq row27924Orientation.signs 32 24 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052653281325032a281a54185414031862173215321ba90435021306320612032105287a184a08485738273b073907380735073b753867263526152605285328132 box27924_10_gram12_run32_eq (box27924_10_gram12_run64_eq))

def box27924_10_gram12 : Tree 12 := .close 88 0x21a6a265a17465b361b2a562b16263526152a281a521a79061a85287a2b6b2a6a184a08465b397838573b253a0626052653281325032a281a54185414031862173215321ba90435021306320612032105287a184a08485738273b073907380735073b75386726352615260528532813254714371b05170314031732153214350213032109783827352735073713273215321a021502121303210a2812130321076b9b17597832173b753437132717031
private theorem box27924_10_gram12_checked : box27924_10_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram12_run (by decide +kernel)

def box27924_10_gram4 : Tree 12 := .split 2 0x85415471 3 7 (53226891698778) box27924_10_gram5 box27924_10_gram12
private theorem box27924_10_gram4_checked : box27924_10_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram4_run box27924_10_gram4_left_eq box27924_10_gram4_right_eq box27924_10_gram5_checked box27924_10_gram12_checked

def box27924_10_gram2 : Tree 12 := .split 0 0x0 1 7 (-150201738871114) box27924_10_gram3 box27924_10_gram4
private theorem box27924_10_gram2_checked : box27924_10_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram2_run box27924_10_gram2_left_eq box27924_10_gram2_right_eq box27924_10_gram3_checked box27924_10_gram4_checked

private def box27924_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram1_right.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_10_gram13_run0 : Option (Grid 12) := box27924_10_gram13_run0Rows.map Grid.ofRows
private theorem box27924_10_gram13_run0_eq : (box27924_10_gram1_right.bind (run row27924Orientation.signs 1 0x3271)) = box27924_10_gram13_run0 := by decide +kernel

private theorem box27924_10_gram13_run : box27924_10_gram1_right.bind (run row27924Orientation.signs 1 0x3271) = box27924_10_gram13_run0 :=
  box27924_10_gram13_run0_eq

def box27924_10_gram13 : Tree 12 := .close 1 0x3271
private theorem box27924_10_gram13_checked : box27924_10_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram13_run (by decide +kernel)

def box27924_10_gram1 : Tree 12 := .split 9 0x321021303210502121303210213082713271 3 7 (82048064533306) box27924_10_gram2 box27924_10_gram13
theorem box27924_10_gram1_checked : box27924_10_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram1_run box27924_10_gram1_left_eq box27924_10_gram1_right_eq box27924_10_gram2_checked box27924_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
