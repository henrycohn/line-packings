module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

/-! # Gram checks for row 27924 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram17_left.bind (run row27924Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27924_15_gram18_run0 : Option (Grid 12) := box27924_15_gram18_run0Rows.map Grid.ofRows
private theorem box27924_15_gram18_run0_eq : (box27924_15_gram17_left.bind (run row27924Orientation.signs 2 0x54718271)) = box27924_15_gram18_run0 := by decide +kernel

private theorem box27924_15_gram18_run : box27924_15_gram17_left.bind (run row27924Orientation.signs 2 0x54718271) = box27924_15_gram18_run0 :=
  box27924_15_gram18_run0_eq

private def box27924_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram18_run0 0 0 3 7 (48103580766648) false).map Grid.toRows)
private def box27924_15_gram18_left : Option (Grid 12) := box27924_15_gram18_leftRows.map Grid.ofRows
private theorem box27924_15_gram18_left_eq : splitChild? row27924Orientation.signs box27924_15_gram18_run0 0 0 3 7 (48103580766648) false = box27924_15_gram18_left := by decide +kernel

private def box27924_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram18_run0 0 0 3 7 (48103580766648) true).map Grid.toRows)
private def box27924_15_gram18_right : Option (Grid 12) := box27924_15_gram18_rightRows.map Grid.ofRows
private theorem box27924_15_gram18_right_eq : splitChild? row27924Orientation.signs box27924_15_gram18_run0 0 0 3 7 (48103580766648) true = box27924_15_gram18_right := by decide +kernel

private def box27924_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram18_left.bind (run row27924Orientation.signs 6 0x915353414371928743759783))).map Grid.toRows)
private def box27924_15_gram19_run0 : Option (Grid 12) := box27924_15_gram19_run0Rows.map Grid.ofRows
private theorem box27924_15_gram19_run0_eq : (box27924_15_gram18_left.bind (run row27924Orientation.signs 6 0x915353414371928743759783)) = box27924_15_gram19_run0 := by decide +kernel

private theorem box27924_15_gram19_run : box27924_15_gram18_left.bind (run row27924Orientation.signs 6 0x915353414371928743759783) = box27924_15_gram19_run0 :=
  box27924_15_gram19_run0_eq

private def box27924_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram19_run0 0 0 1 7 (-102247423112011) false).map Grid.toRows)
private def box27924_15_gram19_left : Option (Grid 12) := box27924_15_gram19_leftRows.map Grid.ofRows
private theorem box27924_15_gram19_left_eq : splitChild? row27924Orientation.signs box27924_15_gram19_run0 0 0 1 7 (-102247423112011) false = box27924_15_gram19_left := by decide +kernel

private def box27924_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram19_run0 0 0 1 7 (-102247423112011) true).map Grid.toRows)
private def box27924_15_gram19_right : Option (Grid 12) := box27924_15_gram19_rightRows.map Grid.ofRows
private theorem box27924_15_gram19_right_eq : splitChild? row27924Orientation.signs box27924_15_gram19_run0 0 0 1 7 (-102247423112011) true = box27924_15_gram19_right := by decide +kernel

private def box27924_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram19_left.bind (run row27924Orientation.signs 4 0x5341547143713271))).map Grid.toRows)
private def box27924_15_gram20_run0 : Option (Grid 12) := box27924_15_gram20_run0Rows.map Grid.ofRows
private theorem box27924_15_gram20_run0_eq : (box27924_15_gram19_left.bind (run row27924Orientation.signs 4 0x5341547143713271)) = box27924_15_gram20_run0 := by decide +kernel

private theorem box27924_15_gram20_run : box27924_15_gram19_left.bind (run row27924Orientation.signs 4 0x5341547143713271) = box27924_15_gram20_run0 :=
  box27924_15_gram20_run0_eq

private def box27924_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram20_run0 0 0 3 7 (38989976360125) false).map Grid.toRows)
private def box27924_15_gram20_left : Option (Grid 12) := box27924_15_gram20_leftRows.map Grid.ofRows
private theorem box27924_15_gram20_left_eq : splitChild? row27924Orientation.signs box27924_15_gram20_run0 0 0 3 7 (38989976360125) false = box27924_15_gram20_left := by decide +kernel

private def box27924_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram20_run0 0 0 3 7 (38989976360125) true).map Grid.toRows)
private def box27924_15_gram20_right : Option (Grid 12) := box27924_15_gram20_rightRows.map Grid.ofRows
private theorem box27924_15_gram20_right_eq : splitChild? row27924Orientation.signs box27924_15_gram20_run0 0 0 3 7 (38989976360125) true = box27924_15_gram20_right := by decide +kernel

private def box27924_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram20_left.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273b753a072a352b451a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a740b397a2b6b475b175ba84a793b873b273b753a072a3529471b451b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753a5415341a04140313270b397b475a384a18497839083847381738073b75343717031))).map Grid.toRows)
private def box27924_15_gram21_run0 : Option (Grid 12) := box27924_15_gram21_run0Rows.map Grid.ofRows
private theorem box27924_15_gram21_run0_eq : (box27924_15_gram20_left.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273b753a072a352b451a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a740b397a2b6b475b175ba84a793b873b273b753a072a3529471b451b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753a5415341a04140313270b397b475a384a18497839083847381738073b75343717031)) = box27924_15_gram21_run0 := by decide +kernel

private def box27924_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram21_run0.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273b753a072a352b451a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a740b397a2b6b475b175ba84a793b873b273b753a072a3529471b451))).map Grid.toRows)
private def box27924_15_gram21_run32 : Option (Grid 12) := box27924_15_gram21_run32Rows.map Grid.ofRows
private theorem box27924_15_gram21_run32_eq : (box27924_15_gram21_run0.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273b753a072a352b451a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a740b397a2b6b475b175ba84a793b873b273b753a072a3529471b451)) = box27924_15_gram21_run32 := by decide +kernel

private def box27924_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram21_run32.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273))).map Grid.toRows)
private def box27924_15_gram21_run64 : Option (Grid 12) := box27924_15_gram21_run64Rows.map Grid.ofRows
private theorem box27924_15_gram21_run64_eq : (box27924_15_gram21_run32.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273)) = box27924_15_gram21_run64 := by decide +kernel

private def box27924_15_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram21_run64.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291))).map Grid.toRows)
private def box27924_15_gram21_run96 : Option (Grid 12) := box27924_15_gram21_run96Rows.map Grid.ofRows
private theorem box27924_15_gram21_run96_eq : (box27924_15_gram21_run64.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291)) = box27924_15_gram21_run96 := by decide +kernel

private def box27924_15_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram21_run96.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1))).map Grid.toRows)
private def box27924_15_gram21_run128 : Option (Grid 12) := box27924_15_gram21_run128Rows.map Grid.ofRows
private theorem box27924_15_gram21_run128_eq : (box27924_15_gram21_run96.bind (run row27924Orientation.signs 32 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1)) = box27924_15_gram21_run128 := by decide +kernel

private def box27924_15_gram21_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram21_run128.bind (run row27924Orientation.signs 2 0x32b7b2a6))).map Grid.toRows)
private def box27924_15_gram21_run160 : Option (Grid 12) := box27924_15_gram21_run160Rows.map Grid.ofRows
private theorem box27924_15_gram21_run160_eq : (box27924_15_gram21_run128.bind (run row27924Orientation.signs 2 0x32b7b2a6)) = box27924_15_gram21_run160 := by decide +kernel

private theorem box27924_15_gram21_run : box27924_15_gram20_left.bind (run row27924Orientation.signs 162 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273b753a072a352b451a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a740b397a2b6b475b175ba84a793b873b273b753a072a3529471b451b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753a5415341a04140313270b397b475a384a18497839083847381738073b75343717031) = box27924_15_gram21_run160 :=
  run_from_eq row27924Orientation.signs 32 130 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273b753a072a352b451a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a740b397a2b6b475b175ba84a793b873b273b753a072a3529471b451b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753a5415341a04140313270b397b475a384a18497839083847381738073b75343717031 box27924_15_gram21_run0_eq (run_from_eq row27924Orientation.signs 32 98 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273b753a072a352b451a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a740b397a2b6b475b175ba84a793b873b273b753a072a3529471b451 box27924_15_gram21_run32_eq (run_from_eq row27924Orientation.signs 32 66 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273 box27924_15_gram21_run64_eq (run_from_eq row27924Orientation.signs 32 34 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291 box27924_15_gram21_run96_eq (run_from_eq row27924Orientation.signs 32 2 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1 box27924_15_gram21_run128_eq (box27924_15_gram21_run160_eq)))))

def box27924_15_gram21 : Tree 12 := .close 162 0x32b7b2a6b3a5a574a274a5b3a793ba53b753a592a392ba6292a1a2914291a541954194a0a1902190a740b397a2b6b2a6a174a793ba73b27391739073b753a372a07292a1a291a091974194a0a1902190a740b397a2b6a174a793ba739173a072a35292a1a291a091974194a0a1902190a740a540a2b6a174a793ba73a072a35292a1a291a091a190a740a540a174a793a072a35292a1a091a190a740a540a2b6ba84a174a793b873b273b753a253a072a352a740a540b397a2b6b475ba84a793b873b273b753a072a352b451a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a740b397a2b6b475b175ba84a793b873b273b753a072a3529471b451b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753a5415341a04140313270b397b475a384a18497839083847381738073b75343717031
private theorem box27924_15_gram21_checked : box27924_15_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram21_run (by decide +kernel)

private def box27924_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram20_right.bind (run row27924Orientation.signs 32 0xa074a054a7935073a592a392a092a072a35292a1a2912190a7b9a5b9a2b6ba84a184a084b8739573b2739273527391738173b753b453ba435341a041403132708130b897b397b475978390838073b753437132717031))).map Grid.toRows)
private def box27924_15_gram22_run0 : Option (Grid 12) := box27924_15_gram22_run0Rows.map Grid.ofRows
private theorem box27924_15_gram22_run0_eq : (box27924_15_gram20_right.bind (run row27924Orientation.signs 32 0xa074a054a7935073a592a392a092a072a35292a1a2912190a7b9a5b9a2b6ba84a184a084b8739573b2739273527391738173b753b453ba435341a041403132708130b897b397b475978390838073b753437132717031)) = box27924_15_gram22_run0 := by decide +kernel

private def box27924_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram22_run0.bind (run row27924Orientation.signs 11 0xa074a054a7935073a592a392a092a072a35292a1a291))).map Grid.toRows)
private def box27924_15_gram22_run32 : Option (Grid 12) := box27924_15_gram22_run32Rows.map Grid.ofRows
private theorem box27924_15_gram22_run32_eq : (box27924_15_gram22_run0.bind (run row27924Orientation.signs 11 0xa074a054a7935073a592a392a092a072a35292a1a291)) = box27924_15_gram22_run32 := by decide +kernel

private theorem box27924_15_gram22_run : box27924_15_gram20_right.bind (run row27924Orientation.signs 43 0xa074a054a7935073a592a392a092a072a35292a1a2912190a7b9a5b9a2b6ba84a184a084b8739573b2739273527391738173b753b453ba435341a041403132708130b897b397b475978390838073b753437132717031) = box27924_15_gram22_run32 :=
  run_from_eq row27924Orientation.signs 32 11 0xa074a054a7935073a592a392a092a072a35292a1a2912190a7b9a5b9a2b6ba84a184a084b8739573b2739273527391738173b753b453ba435341a041403132708130b897b397b475978390838073b753437132717031 box27924_15_gram22_run0_eq (box27924_15_gram22_run32_eq)

def box27924_15_gram22 : Tree 12 := .close 43 0xa074a054a7935073a592a392a092a072a35292a1a2912190a7b9a5b9a2b6ba84a184a084b8739573b2739273527391738173b753b453ba435341a041403132708130b897b397b475978390838073b753437132717031
private theorem box27924_15_gram22_checked : box27924_15_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram22_run (by decide +kernel)

def box27924_15_gram20 : Tree 12 := .split 4 0x5341547143713271 3 7 (38989976360125) box27924_15_gram21 box27924_15_gram22
private theorem box27924_15_gram20_checked : box27924_15_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram20_run box27924_15_gram20_left_eq box27924_15_gram20_right_eq box27924_15_gram21_checked box27924_15_gram22_checked

private def box27924_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27924_15_gram23_run0 : Option (Grid 12) := box27924_15_gram23_run0Rows.map Grid.ofRows
private theorem box27924_15_gram23_run0_eq : (box27924_15_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371)) = box27924_15_gram23_run0 := by decide +kernel

private theorem box27924_15_gram23_run : box27924_15_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371) = box27924_15_gram23_run0 :=
  box27924_15_gram23_run0_eq

private def box27924_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram23_run0 0 0 3 7 (38989976360125) false).map Grid.toRows)
private def box27924_15_gram23_left : Option (Grid 12) := box27924_15_gram23_leftRows.map Grid.ofRows
private theorem box27924_15_gram23_left_eq : splitChild? row27924Orientation.signs box27924_15_gram23_run0 0 0 3 7 (38989976360125) false = box27924_15_gram23_left := by decide +kernel

private def box27924_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram23_run0 0 0 3 7 (38989976360125) true).map Grid.toRows)
private def box27924_15_gram23_right : Option (Grid 12) := box27924_15_gram23_rightRows.map Grid.ofRows
private theorem box27924_15_gram23_right_eq : splitChild? row27924Orientation.signs box27924_15_gram23_run0 0 0 3 7 (38989976360125) true = box27924_15_gram23_right := by decide +kernel

private def box27924_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram23_left.bind (run row27924Orientation.signs 32 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352a540b397a2b6ba84b475a084a793b873b2739273527391735073b753a5415341a04140313270b397a384a184978384738073b75343717031))).map Grid.toRows)
private def box27924_15_gram24_run0 : Option (Grid 12) := box27924_15_gram24_run0Rows.map Grid.ofRows
private theorem box27924_15_gram24_run0_eq : (box27924_15_gram23_left.bind (run row27924Orientation.signs 32 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352a540b397a2b6ba84b475a084a793b873b2739273527391735073b753a5415341a04140313270b397a384a184978384738073b75343717031)) = box27924_15_gram24_run0 := by decide +kernel

private def box27924_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram24_run0.bind (run row27924Orientation.signs 32 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873))).map Grid.toRows)
private def box27924_15_gram24_run32 : Option (Grid 12) := box27924_15_gram24_run32Rows.map Grid.ofRows
private theorem box27924_15_gram24_run32_eq : (box27924_15_gram24_run0.bind (run row27924Orientation.signs 32 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873)) = box27924_15_gram24_run32 := by decide +kernel

private def box27924_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram24_run32.bind (run row27924Orientation.signs 32 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397))).map Grid.toRows)
private def box27924_15_gram24_run64 : Option (Grid 12) := box27924_15_gram24_run64Rows.map Grid.ofRows
private theorem box27924_15_gram24_run64_eq : (box27924_15_gram24_run32.bind (run row27924Orientation.signs 32 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397)) = box27924_15_gram24_run64 := by decide +kernel

private def box27924_15_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram24_run64.bind (run row27924Orientation.signs 25 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753))).map Grid.toRows)
private def box27924_15_gram24_run96 : Option (Grid 12) := box27924_15_gram24_run96Rows.map Grid.ofRows
private theorem box27924_15_gram24_run96_eq : (box27924_15_gram24_run64.bind (run row27924Orientation.signs 25 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753)) = box27924_15_gram24_run96 := by decide +kernel

private theorem box27924_15_gram24_run : box27924_15_gram23_left.bind (run row27924Orientation.signs 121 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352a540b397a2b6ba84b475a084a793b873b2739273527391735073b753a5415341a04140313270b397a384a184978384738073b75343717031) = box27924_15_gram24_run96 :=
  run_from_eq row27924Orientation.signs 32 89 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352a540b397a2b6ba84b475a084a793b873b2739273527391735073b753a5415341a04140313270b397a384a184978384738073b75343717031 box27924_15_gram24_run0_eq (run_from_eq row27924Orientation.signs 32 57 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873 box27924_15_gram24_run32_eq (run_from_eq row27924Orientation.signs 32 25 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397 box27924_15_gram24_run64_eq (box27924_15_gram24_run96_eq)))

private def box27924_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram24_run96 0 0 1 7 (-97078062314982) false).map Grid.toRows)
private def box27924_15_gram24_left : Option (Grid 12) := box27924_15_gram24_leftRows.map Grid.ofRows
private theorem box27924_15_gram24_left_eq : splitChild? row27924Orientation.signs box27924_15_gram24_run96 0 0 1 7 (-97078062314982) false = box27924_15_gram24_left := by decide +kernel

private def box27924_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram24_run96 0 0 1 7 (-97078062314982) true).map Grid.toRows)
private def box27924_15_gram24_right : Option (Grid 12) := box27924_15_gram24_rightRows.map Grid.ofRows
private theorem box27924_15_gram24_right_eq : splitChild? row27924Orientation.signs box27924_15_gram24_run96 0 0 1 7 (-97078062314982) true = box27924_15_gram24_right := by decide +kernel

private def box27924_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram24_left.bind (run row27924Orientation.signs 32 0x21a992b7a2b6b2a6a174a793b273927391732173ba53b753a253a592a35292a1a291927197419541534194a0a19092703270a540b397a2b6ba84a184a0849083b8738473b27352739173217380735073b753b453a07294715471537143717031a740))).map Grid.toRows)
private def box27924_15_gram25_run0 : Option (Grid 12) := box27924_15_gram25_run0Rows.map Grid.ofRows
private theorem box27924_15_gram25_run0_eq : (box27924_15_gram24_left.bind (run row27924Orientation.signs 32 0x21a992b7a2b6b2a6a174a793b273927391732173ba53b753a253a592a35292a1a291927197419541534194a0a19092703270a540b397a2b6ba84a184a0849083b8738473b27352739173217380735073b753b453a07294715471537143717031a740)) = box27924_15_gram25_run0 := by decide +kernel

private def box27924_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram25_run0.bind (run row27924Orientation.signs 17 0x21a992b7a2b6b2a6a174a793b273927391732173ba53b753a253a592a35292a1a291))).map Grid.toRows)
private def box27924_15_gram25_run32 : Option (Grid 12) := box27924_15_gram25_run32Rows.map Grid.ofRows
private theorem box27924_15_gram25_run32_eq : (box27924_15_gram25_run0.bind (run row27924Orientation.signs 17 0x21a992b7a2b6b2a6a174a793b273927391732173ba53b753a253a592a35292a1a291)) = box27924_15_gram25_run32 := by decide +kernel

private theorem box27924_15_gram25_run : box27924_15_gram24_left.bind (run row27924Orientation.signs 49 0x21a992b7a2b6b2a6a174a793b273927391732173ba53b753a253a592a35292a1a291927197419541534194a0a19092703270a540b397a2b6ba84a184a0849083b8738473b27352739173217380735073b753b453a07294715471537143717031a740) = box27924_15_gram25_run32 :=
  run_from_eq row27924Orientation.signs 32 17 0x21a992b7a2b6b2a6a174a793b273927391732173ba53b753a253a592a35292a1a291927197419541534194a0a19092703270a540b397a2b6ba84a184a0849083b8738473b27352739173217380735073b753b453a07294715471537143717031a740 box27924_15_gram25_run0_eq (box27924_15_gram25_run32_eq)

def box27924_15_gram25 : Tree 12 := .close 49 0x21a992b7a2b6b2a6a174a793b273927391732173ba53b753a253a592a35292a1a291927197419541534194a0a19092703270a540b397a2b6ba84a184a0849083b8738473b27352739173217380735073b753b453a07294715471537143717031a740
private theorem box27924_15_gram25_checked : box27924_15_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram25_run (by decide +kernel)

private def box27924_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram24_right.bind (run row27924Orientation.signs 29 0x321021a932b7b397a2b6b2a6a174a793b273927391732173ba53b753a253a35253413270a540a2b6ba84a08484735073b453a072547143717031))).map Grid.toRows)
private def box27924_15_gram26_run0 : Option (Grid 12) := box27924_15_gram26_run0Rows.map Grid.ofRows
private theorem box27924_15_gram26_run0_eq : (box27924_15_gram24_right.bind (run row27924Orientation.signs 29 0x321021a932b7b397a2b6b2a6a174a793b273927391732173ba53b753a253a35253413270a540a2b6ba84a08484735073b453a072547143717031)) = box27924_15_gram26_run0 := by decide +kernel

private theorem box27924_15_gram26_run : box27924_15_gram24_right.bind (run row27924Orientation.signs 29 0x321021a932b7b397a2b6b2a6a174a793b273927391732173ba53b753a253a35253413270a540a2b6ba84a08484735073b453a072547143717031) = box27924_15_gram26_run0 :=
  box27924_15_gram26_run0_eq

def box27924_15_gram26 : Tree 12 := .close 29 0x321021a932b7b397a2b6b2a6a174a793b273927391732173ba53b753a253a35253413270a540a2b6ba84a08484735073b453a072547143717031
private theorem box27924_15_gram26_checked : box27924_15_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram26_run (by decide +kernel)

def box27924_15_gram24 : Tree 12 := .split 121 0xa2b6a793a253a072a352ba40a740a540a2b6a793a253a072a352a091a190ba40a740a540b397a2b6b475a793b273b073b753a253a072a352a091a740a540ba84a793a253a072a352a740a540b397a2b6b475ba84a793b873a253a072a352b451a740a540b273b753a253a072a740a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352b451a540b397a2b6b475b175ba84a793b873b273b753a072a352a540b397a2b6ba84b475a084a793b873b2739273527391735073b753a5415341a04140313270b397a384a184978384738073b75343717031 1 7 (-97078062314982) box27924_15_gram25 box27924_15_gram26
private theorem box27924_15_gram24_checked : box27924_15_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram24_run box27924_15_gram24_left_eq box27924_15_gram24_right_eq box27924_15_gram25_checked box27924_15_gram26_checked

private def box27924_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram23_right.bind (run row27924Orientation.signs 30 0xa174a793a392a192a35292a1a291a2b6ba84a184b873b2739273527391732173b753847153413270b897b397b475a574a79397838173b75343717031))).map Grid.toRows)
private def box27924_15_gram27_run0 : Option (Grid 12) := box27924_15_gram27_run0Rows.map Grid.ofRows
private theorem box27924_15_gram27_run0_eq : (box27924_15_gram23_right.bind (run row27924Orientation.signs 30 0xa174a793a392a192a35292a1a291a2b6ba84a184b873b2739273527391732173b753847153413270b897b397b475a574a79397838173b75343717031)) = box27924_15_gram27_run0 := by decide +kernel

private theorem box27924_15_gram27_run : box27924_15_gram23_right.bind (run row27924Orientation.signs 30 0xa174a793a392a192a35292a1a291a2b6ba84a184b873b2739273527391732173b753847153413270b897b397b475a574a79397838173b75343717031) = box27924_15_gram27_run0 :=
  box27924_15_gram27_run0_eq

def box27924_15_gram27 : Tree 12 := .close 30 0xa174a793a392a192a35292a1a291a2b6ba84a184b873b2739273527391732173b753847153413270b897b397b475a574a79397838173b75343717031
private theorem box27924_15_gram27_checked : box27924_15_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram27_run (by decide +kernel)

def box27924_15_gram23 : Tree 12 := .split 3 0x534154714371 3 7 (38989976360125) box27924_15_gram24 box27924_15_gram27
private theorem box27924_15_gram23_checked : box27924_15_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram23_run box27924_15_gram23_left_eq box27924_15_gram23_right_eq box27924_15_gram24_checked box27924_15_gram27_checked

def box27924_15_gram19 : Tree 12 := .split 6 0x915353414371928743759783 1 7 (-102247423112011) box27924_15_gram20 box27924_15_gram23
private theorem box27924_15_gram19_checked : box27924_15_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram19_run box27924_15_gram19_left_eq box27924_15_gram19_right_eq box27924_15_gram20_checked box27924_15_gram23_checked

private def box27924_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram18_right.bind (run row27924Orientation.signs 6 0x928743759175978353713271))).map Grid.toRows)
private def box27924_15_gram28_run0 : Option (Grid 12) := box27924_15_gram28_run0Rows.map Grid.ofRows
private theorem box27924_15_gram28_run0_eq : (box27924_15_gram18_right.bind (run row27924Orientation.signs 6 0x928743759175978353713271)) = box27924_15_gram28_run0 := by decide +kernel

private theorem box27924_15_gram28_run : box27924_15_gram18_right.bind (run row27924Orientation.signs 6 0x928743759175978353713271) = box27924_15_gram28_run0 :=
  box27924_15_gram28_run0_eq

private def box27924_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram28_run0 0 0 1 7 (-102247423112011) false).map Grid.toRows)
private def box27924_15_gram28_left : Option (Grid 12) := box27924_15_gram28_leftRows.map Grid.ofRows
private theorem box27924_15_gram28_left_eq : splitChild? row27924Orientation.signs box27924_15_gram28_run0 0 0 1 7 (-102247423112011) false = box27924_15_gram28_left := by decide +kernel

private def box27924_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram28_run0 0 0 1 7 (-102247423112011) true).map Grid.toRows)
private def box27924_15_gram28_right : Option (Grid 12) := box27924_15_gram28_rightRows.map Grid.ofRows
private theorem box27924_15_gram28_right_eq : splitChild? row27924Orientation.signs box27924_15_gram28_run0 0 0 1 7 (-102247423112011) true = box27924_15_gram28_right := by decide +kernel

private def box27924_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram28_left.bind (run row27924Orientation.signs 26 0x3210b3976573b75360522130632032108597b39795735073b75360525341a041403121303210b897507354714371827132717031))).map Grid.toRows)
private def box27924_15_gram29_run0 : Option (Grid 12) := box27924_15_gram29_run0Rows.map Grid.ofRows
private theorem box27924_15_gram29_run0_eq : (box27924_15_gram28_left.bind (run row27924Orientation.signs 26 0x3210b3976573b75360522130632032108597b39795735073b75360525341a041403121303210b897507354714371827132717031)) = box27924_15_gram29_run0 := by decide +kernel

private theorem box27924_15_gram29_run : box27924_15_gram28_left.bind (run row27924Orientation.signs 26 0x3210b3976573b75360522130632032108597b39795735073b75360525341a041403121303210b897507354714371827132717031) = box27924_15_gram29_run0 :=
  box27924_15_gram29_run0_eq

private def box27924_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram29_run0 0 0 3 7 (57217185173171) false).map Grid.toRows)
private def box27924_15_gram29_left : Option (Grid 12) := box27924_15_gram29_leftRows.map Grid.ofRows
private theorem box27924_15_gram29_left_eq : splitChild? row27924Orientation.signs box27924_15_gram29_run0 0 0 3 7 (57217185173171) false = box27924_15_gram29_left := by decide +kernel

private def box27924_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram29_run0 0 0 3 7 (57217185173171) true).map Grid.toRows)
private def box27924_15_gram29_right : Option (Grid 12) := box27924_15_gram29_rightRows.map Grid.ofRows
private theorem box27924_15_gram29_right_eq : splitChild? row27924Orientation.signs box27924_15_gram29_run0 0 0 3 7 (57217185173171) true = box27924_15_gram29_right := by decide +kernel

private def box27924_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram29_left.bind (run row27924Orientation.signs 22 0x21a9a2b6ba84a184b87392739173b753b453b253ba4384715341b3975287b4759783857382738173b7534371))).map Grid.toRows)
private def box27924_15_gram30_run0 : Option (Grid 12) := box27924_15_gram30_run0Rows.map Grid.ofRows
private theorem box27924_15_gram30_run0_eq : (box27924_15_gram29_left.bind (run row27924Orientation.signs 22 0x21a9a2b6ba84a184b87392739173b753b453b253ba4384715341b3975287b4759783857382738173b7534371)) = box27924_15_gram30_run0 := by decide +kernel

private theorem box27924_15_gram30_run : box27924_15_gram29_left.bind (run row27924Orientation.signs 22 0x21a9a2b6ba84a184b87392739173b753b453b253ba4384715341b3975287b4759783857382738173b7534371) = box27924_15_gram30_run0 :=
  box27924_15_gram30_run0_eq

def box27924_15_gram30 : Tree 12 := .close 22 0x21a9a2b6ba84a184b87392739173b753b453b253ba4384715341b3975287b4759783857382738173b7534371
private theorem box27924_15_gram30_checked : box27924_15_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram30_run (by decide +kernel)

private def box27924_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram29_right.bind (run row27924Orientation.signs 32 0xa265a58465b3a5626352a891a29121303210b397a2b6a18465b392739173b753b2538471a5415341ba9021306320b3975287a0849783857382738173b0738073b7536352437132717031))).map Grid.toRows)
private def box27924_15_gram31_run0 : Option (Grid 12) := box27924_15_gram31_run0Rows.map Grid.ofRows
private theorem box27924_15_gram31_run0_eq : (box27924_15_gram29_right.bind (run row27924Orientation.signs 32 0xa265a58465b3a5626352a891a29121303210b397a2b6a18465b392739173b753b2538471a5415341ba9021306320b3975287a0849783857382738173b0738073b7536352437132717031)) = box27924_15_gram31_run0 := by decide +kernel

private def box27924_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram31_run0.bind (run row27924Orientation.signs 5 0xa265a58465b3a5626352))).map Grid.toRows)
private def box27924_15_gram31_run32 : Option (Grid 12) := box27924_15_gram31_run32Rows.map Grid.ofRows
private theorem box27924_15_gram31_run32_eq : (box27924_15_gram31_run0.bind (run row27924Orientation.signs 5 0xa265a58465b3a5626352)) = box27924_15_gram31_run32 := by decide +kernel

private theorem box27924_15_gram31_run : box27924_15_gram29_right.bind (run row27924Orientation.signs 37 0xa265a58465b3a5626352a891a29121303210b397a2b6a18465b392739173b753b2538471a5415341ba9021306320b3975287a0849783857382738173b0738073b7536352437132717031) = box27924_15_gram31_run32 :=
  run_from_eq row27924Orientation.signs 32 5 0xa265a58465b3a5626352a891a29121303210b397a2b6a18465b392739173b753b2538471a5415341ba9021306320b3975287a0849783857382738173b0738073b7536352437132717031 box27924_15_gram31_run0_eq (box27924_15_gram31_run32_eq)

def box27924_15_gram31 : Tree 12 := .close 37 0xa265a58465b3a5626352a891a29121303210b397a2b6a18465b392739173b753b2538471a5415341ba9021306320b3975287a0849783857382738173b0738073b7536352437132717031
private theorem box27924_15_gram31_checked : box27924_15_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram31_run (by decide +kernel)

def box27924_15_gram29 : Tree 12 := .split 26 0x3210b3976573b75360522130632032108597b39795735073b75360525341a041403121303210b897507354714371827132717031 3 7 (57217185173171) box27924_15_gram30 box27924_15_gram31
private theorem box27924_15_gram29_checked : box27924_15_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram29_run box27924_15_gram29_left_eq box27924_15_gram29_right_eq box27924_15_gram30_checked box27924_15_gram31_checked

private def box27924_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram28_right.bind (run row27924Orientation.signs 7 0x847185415341b897817354714371))).map Grid.toRows)
private def box27924_15_gram32_run0 : Option (Grid 12) := box27924_15_gram32_run0Rows.map Grid.ofRows
private theorem box27924_15_gram32_run0_eq : (box27924_15_gram28_right.bind (run row27924Orientation.signs 7 0x847185415341b897817354714371)) = box27924_15_gram32_run0 := by decide +kernel

private theorem box27924_15_gram32_run : box27924_15_gram28_right.bind (run row27924Orientation.signs 7 0x847185415341b897817354714371) = box27924_15_gram32_run0 :=
  box27924_15_gram32_run0_eq

private def box27924_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram32_run0 0 0 3 7 (57217185173171) false).map Grid.toRows)
private def box27924_15_gram32_left : Option (Grid 12) := box27924_15_gram32_leftRows.map Grid.ofRows
private theorem box27924_15_gram32_left_eq : splitChild? row27924Orientation.signs box27924_15_gram32_run0 0 0 3 7 (57217185173171) false = box27924_15_gram32_left := by decide +kernel

private def box27924_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram32_run0 0 0 3 7 (57217185173171) true).map Grid.toRows)
private def box27924_15_gram32_right : Option (Grid 12) := box27924_15_gram32_rightRows.map Grid.ofRows
private theorem box27924_15_gram32_right_eq : splitChild? row27924Orientation.signs box27924_15_gram32_run0 0 0 3 7 (57217185173171) true = box27924_15_gram32_right := by decide +kernel

private def box27924_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram32_left.bind (run row27924Orientation.signs 26 0x7321321021a9a2b6ba84a174b873b273927391732173b753b453a791847153413270b397b475a184978391738173b75343717031))).map Grid.toRows)
private def box27924_15_gram33_run0 : Option (Grid 12) := box27924_15_gram33_run0Rows.map Grid.ofRows
private theorem box27924_15_gram33_run0_eq : (box27924_15_gram32_left.bind (run row27924Orientation.signs 26 0x7321321021a9a2b6ba84a174b873b273927391732173b753b453a791847153413270b397b475a184978391738173b75343717031)) = box27924_15_gram33_run0 := by decide +kernel

private theorem box27924_15_gram33_run : box27924_15_gram32_left.bind (run row27924Orientation.signs 26 0x7321321021a9a2b6ba84a174b873b273927391732173b753b453a791847153413270b397b475a184978391738173b75343717031) = box27924_15_gram33_run0 :=
  box27924_15_gram33_run0_eq

def box27924_15_gram33 : Tree 12 := .close 26 0x7321321021a9a2b6ba84a174b873b273927391732173b753b453a791847153413270b397b475a184978391738173b75343717031
private theorem box27924_15_gram33_checked : box27924_15_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram33_run (by decide +kernel)

private def box27924_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram32_right.bind (run row27924Orientation.signs 32 0x90a49073a0927092a07292a1a791a291a2b6ba84a174b873b753b253ba43a891a791a39194712130b3975287b475a18485739273827391739073b7538471534140313270b39797838173b753437132717031))).map Grid.toRows)
private def box27924_15_gram34_run0 : Option (Grid 12) := box27924_15_gram34_run0Rows.map Grid.ofRows
private theorem box27924_15_gram34_run0_eq : (box27924_15_gram32_right.bind (run row27924Orientation.signs 32 0x90a49073a0927092a07292a1a791a291a2b6ba84a174b873b753b253ba43a891a791a39194712130b3975287b475a18485739273827391739073b7538471534140313270b39797838173b753437132717031)) = box27924_15_gram34_run0 := by decide +kernel

private def box27924_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram34_run0.bind (run row27924Orientation.signs 9 0x90a49073a0927092a07292a1a791a291a2b6))).map Grid.toRows)
private def box27924_15_gram34_run32 : Option (Grid 12) := box27924_15_gram34_run32Rows.map Grid.ofRows
private theorem box27924_15_gram34_run32_eq : (box27924_15_gram34_run0.bind (run row27924Orientation.signs 9 0x90a49073a0927092a07292a1a791a291a2b6)) = box27924_15_gram34_run32 := by decide +kernel

private theorem box27924_15_gram34_run : box27924_15_gram32_right.bind (run row27924Orientation.signs 41 0x90a49073a0927092a07292a1a791a291a2b6ba84a174b873b753b253ba43a891a791a39194712130b3975287b475a18485739273827391739073b7538471534140313270b39797838173b753437132717031) = box27924_15_gram34_run32 :=
  run_from_eq row27924Orientation.signs 32 9 0x90a49073a0927092a07292a1a791a291a2b6ba84a174b873b753b253ba43a891a791a39194712130b3975287b475a18485739273827391739073b7538471534140313270b39797838173b753437132717031 box27924_15_gram34_run0_eq (box27924_15_gram34_run32_eq)

def box27924_15_gram34 : Tree 12 := .close 41 0x90a49073a0927092a07292a1a791a291a2b6ba84a174b873b753b253ba43a891a791a39194712130b3975287b475a18485739273827391739073b7538471534140313270b39797838173b753437132717031
private theorem box27924_15_gram34_checked : box27924_15_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram34_run (by decide +kernel)

def box27924_15_gram32 : Tree 12 := .split 7 0x847185415341b897817354714371 3 7 (57217185173171) box27924_15_gram33 box27924_15_gram34
private theorem box27924_15_gram32_checked : box27924_15_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram32_run box27924_15_gram32_left_eq box27924_15_gram32_right_eq box27924_15_gram33_checked box27924_15_gram34_checked

def box27924_15_gram28 : Tree 12 := .split 6 0x928743759175978353713271 1 7 (-102247423112011) box27924_15_gram29 box27924_15_gram32
private theorem box27924_15_gram28_checked : box27924_15_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram28_run box27924_15_gram28_left_eq box27924_15_gram28_right_eq box27924_15_gram29_checked box27924_15_gram32_checked

def box27924_15_gram18 : Tree 12 := .split 2 0x54718271 3 7 (48103580766648) box27924_15_gram19 box27924_15_gram28
theorem box27924_15_gram18_checked : box27924_15_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram18_run box27924_15_gram18_left_eq box27924_15_gram18_right_eq box27924_15_gram19_checked box27924_15_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
