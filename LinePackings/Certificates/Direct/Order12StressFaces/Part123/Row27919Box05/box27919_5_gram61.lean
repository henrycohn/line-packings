module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

/-! # Gram checks for row 27919 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram60_left.bind (run row27919Orientation.signs 7 0x8541502121303210547182713271))).map Grid.toRows)
private def box27919_5_gram61_run0 : Option (Grid 12) := box27919_5_gram61_run0Rows.map Grid.ofRows
private theorem box27919_5_gram61_run0_eq : (box27919_5_gram60_left.bind (run row27919Orientation.signs 7 0x8541502121303210547182713271)) = box27919_5_gram61_run0 := by decide +kernel

private theorem box27919_5_gram61_run : box27919_5_gram60_left.bind (run row27919Orientation.signs 7 0x8541502121303210547182713271) = box27919_5_gram61_run0 :=
  box27919_5_gram61_run0_eq

private def box27919_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram61_run0 0 0 3 7 (89116408366095) false).map Grid.toRows)
private def box27919_5_gram61_left : Option (Grid 12) := box27919_5_gram61_leftRows.map Grid.ofRows
private theorem box27919_5_gram61_left_eq : splitChild? row27919Orientation.signs box27919_5_gram61_run0 0 0 3 7 (89116408366095) false = box27919_5_gram61_left := by decide +kernel

private def box27919_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram61_run0 0 0 3 7 (89116408366095) true).map Grid.toRows)
private def box27919_5_gram61_right : Option (Grid 12) := box27919_5_gram61_rightRows.map Grid.ofRows
private theorem box27919_5_gram61_right_eq : splitChild? row27919Orientation.signs box27919_5_gram61_run0 0 0 3 7 (89116408366095) true = box27919_5_gram61_right := by decide +kernel

private def box27919_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram61_left.bind (run row27919Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27919_5_gram62_run0 : Option (Grid 12) := box27919_5_gram62_run0Rows.map Grid.ofRows
private theorem box27919_5_gram62_run0_eq : (box27919_5_gram61_left.bind (run row27919Orientation.signs 1 0x4350)) = box27919_5_gram62_run0 := by decide +kernel

private theorem box27919_5_gram62_run : box27919_5_gram61_left.bind (run row27919Orientation.signs 1 0x4350) = box27919_5_gram62_run0 :=
  box27919_5_gram62_run0_eq

private def box27919_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram62_run0 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27919_5_gram62_left : Option (Grid 12) := box27919_5_gram62_leftRows.map Grid.ofRows
private theorem box27919_5_gram62_left_eq : splitChild? row27919Orientation.signs box27919_5_gram62_run0 0 0 1 7 (-100805217387497) false = box27919_5_gram62_left := by decide +kernel

private def box27919_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram62_run0 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27919_5_gram62_right : Option (Grid 12) := box27919_5_gram62_rightRows.map Grid.ofRows
private theorem box27919_5_gram62_right_eq : splitChild? row27919Orientation.signs box27919_5_gram62_run0 0 0 1 7 (-100805217387497) true = box27919_5_gram62_right := by decide +kernel

private def box27919_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram62_left.bind (run row27919Orientation.signs 18 0x32105021984021303210807340319450435021303210b175b78154714371827132717031))).map Grid.toRows)
private def box27919_5_gram63_run0 : Option (Grid 12) := box27919_5_gram63_run0Rows.map Grid.ofRows
private theorem box27919_5_gram63_run0_eq : (box27919_5_gram62_left.bind (run row27919Orientation.signs 18 0x32105021984021303210807340319450435021303210b175b78154714371827132717031)) = box27919_5_gram63_run0 := by decide +kernel

private theorem box27919_5_gram63_run : box27919_5_gram62_left.bind (run row27919Orientation.signs 18 0x32105021984021303210807340319450435021303210b175b78154714371827132717031) = box27919_5_gram63_run0 :=
  box27919_5_gram63_run0_eq

private def box27919_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram63_run0 0 0 3 7 (77427599344693) false).map Grid.toRows)
private def box27919_5_gram63_left : Option (Grid 12) := box27919_5_gram63_leftRows.map Grid.ofRows
private theorem box27919_5_gram63_left_eq : splitChild? row27919Orientation.signs box27919_5_gram63_run0 0 0 3 7 (77427599344693) false = box27919_5_gram63_left := by decide +kernel

private def box27919_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram63_run0 0 0 3 7 (77427599344693) true).map Grid.toRows)
private def box27919_5_gram63_right : Option (Grid 12) := box27919_5_gram63_rightRows.map Grid.ofRows
private theorem box27919_5_gram63_right_eq : splitChild? row27919Orientation.signs box27919_5_gram63_run0 0 0 3 7 (77427599344693) true = box27919_5_gram63_right := by decide +kernel

private def box27919_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram63_left.bind (run row27919Orientation.signs 32 0x92b6608464a9962092b6608464a99683b281632063b9608464a99683632063b9b175b3846084968363b964a9b4759683a54163b9b3849683925363b9b3875287b785b475a194b3849683917363529152b78185416320b785b475a394608498738573527390739753945392537053b152b781b281847185415341403198709783827381738073975343717031))).map Grid.toRows)
private def box27919_5_gram64_run0 : Option (Grid 12) := box27919_5_gram64_run0Rows.map Grid.ofRows
private theorem box27919_5_gram64_run0_eq : (box27919_5_gram63_left.bind (run row27919Orientation.signs 32 0x92b6608464a9962092b6608464a99683b281632063b9608464a99683632063b9b175b3846084968363b964a9b4759683a54163b9b3849683925363b9b3875287b785b475a194b3849683917363529152b78185416320b785b475a394608498738573527390739753945392537053b152b781b281847185415341403198709783827381738073975343717031)) = box27919_5_gram64_run0 := by decide +kernel

private def box27919_5_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram64_run0.bind (run row27919Orientation.signs 32 0x92b6608464a9962092b6608464a99683b281632063b9608464a99683632063b9b175b3846084968363b964a9b4759683a54163b9b3849683925363b9b3875287b785b475a194b38496839173))).map Grid.toRows)
private def box27919_5_gram64_run32 : Option (Grid 12) := box27919_5_gram64_run32Rows.map Grid.ofRows
private theorem box27919_5_gram64_run32_eq : (box27919_5_gram64_run0.bind (run row27919Orientation.signs 32 0x92b6608464a9962092b6608464a99683b281632063b9608464a99683632063b9b175b3846084968363b964a9b4759683a54163b9b3849683925363b9b3875287b785b475a194b38496839173)) = box27919_5_gram64_run32 := by decide +kernel

private def box27919_5_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram64_run32.bind (run row27919Orientation.signs 6 0x92b6608464a9962092b66084))).map Grid.toRows)
private def box27919_5_gram64_run64 : Option (Grid 12) := box27919_5_gram64_run64Rows.map Grid.ofRows
private theorem box27919_5_gram64_run64_eq : (box27919_5_gram64_run32.bind (run row27919Orientation.signs 6 0x92b6608464a9962092b66084)) = box27919_5_gram64_run64 := by decide +kernel

private theorem box27919_5_gram64_run : box27919_5_gram63_left.bind (run row27919Orientation.signs 70 0x92b6608464a9962092b6608464a99683b281632063b9608464a99683632063b9b175b3846084968363b964a9b4759683a54163b9b3849683925363b9b3875287b785b475a194b3849683917363529152b78185416320b785b475a394608498738573527390739753945392537053b152b781b281847185415341403198709783827381738073975343717031) = box27919_5_gram64_run64 :=
  run_from_eq row27919Orientation.signs 32 38 0x92b6608464a9962092b6608464a99683b281632063b9608464a99683632063b9b175b3846084968363b964a9b4759683a54163b9b3849683925363b9b3875287b785b475a194b3849683917363529152b78185416320b785b475a394608498738573527390739753945392537053b152b781b281847185415341403198709783827381738073975343717031 box27919_5_gram64_run0_eq (run_from_eq row27919Orientation.signs 32 6 0x92b6608464a9962092b6608464a99683b281632063b9608464a99683632063b9b175b3846084968363b964a9b4759683a54163b9b3849683925363b9b3875287b785b475a194b38496839173 box27919_5_gram64_run32_eq (box27919_5_gram64_run64_eq))

private def box27919_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram64_run64 0 0 1 7 (-106649621898198) false).map Grid.toRows)
private def box27919_5_gram64_left : Option (Grid 12) := box27919_5_gram64_leftRows.map Grid.ofRows
private theorem box27919_5_gram64_left_eq : splitChild? row27919Orientation.signs box27919_5_gram64_run64 0 0 1 7 (-106649621898198) false = box27919_5_gram64_left := by decide +kernel

private def box27919_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram64_run64 0 0 1 7 (-106649621898198) true).map Grid.toRows)
private def box27919_5_gram64_right : Option (Grid 12) := box27919_5_gram64_rightRows.map Grid.ofRows
private theorem box27919_5_gram64_right_eq : splitChild? row27919Orientation.signs box27919_5_gram64_run64 0 0 1 7 (-106649621898198) true = box27919_5_gram64_right := by decide +kernel

private def box27919_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram64_left.bind (run row27919Orientation.signs 26 0xa563a54365b2a592a532b28153412130632063b9b387528792a6a395a295b175b38482738173a543b78154714371827132719620))).map Grid.toRows)
private def box27919_5_gram65_run0 : Option (Grid 12) := box27919_5_gram65_run0Rows.map Grid.ofRows
private theorem box27919_5_gram65_run0_eq : (box27919_5_gram64_left.bind (run row27919Orientation.signs 26 0xa563a54365b2a592a532b28153412130632063b9b387528792a6a395a295b175b38482738173a543b78154714371827132719620)) = box27919_5_gram65_run0 := by decide +kernel

private theorem box27919_5_gram65_run : box27919_5_gram64_left.bind (run row27919Orientation.signs 26 0xa563a54365b2a592a532b28153412130632063b9b387528792a6a395a295b175b38482738173a543b78154714371827132719620) = box27919_5_gram65_run0 :=
  box27919_5_gram65_run0_eq

def box27919_5_gram65 : Tree 12 := .close 26 0xa563a54365b2a592a532b28153412130632063b9b387528792a6a395a295b175b38482738173a543b78154714371827132719620
private theorem box27919_5_gram65_checked : box27919_5_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram65_run (by decide +kernel)

private def box27919_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram64_right.bind (run row27919Orientation.signs 8 0x90a49453a0625341a295a54354714371))).map Grid.toRows)
private def box27919_5_gram66_run0 : Option (Grid 12) := box27919_5_gram66_run0Rows.map Grid.ofRows
private theorem box27919_5_gram66_run0_eq : (box27919_5_gram64_right.bind (run row27919Orientation.signs 8 0x90a49453a0625341a295a54354714371)) = box27919_5_gram66_run0 := by decide +kernel

private theorem box27919_5_gram66_run : box27919_5_gram64_right.bind (run row27919Orientation.signs 8 0x90a49453a0625341a295a54354714371) = box27919_5_gram66_run0 :=
  box27919_5_gram66_run0_eq

def box27919_5_gram66 : Tree 12 := .close 8 0x90a49453a0625341a295a54354714371
private theorem box27919_5_gram66_checked : box27919_5_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram66_run (by decide +kernel)

def box27919_5_gram64 : Tree 12 := .split 70 0x92b6608464a9962092b6608464a99683b281632063b9608464a99683632063b9b175b3846084968363b964a9b4759683a54163b9b3849683925363b9b3875287b785b475a194b3849683917363529152b78185416320b785b475a394608498738573527390739753945392537053b152b781b281847185415341403198709783827381738073975343717031 1 7 (-106649621898198) box27919_5_gram65 box27919_5_gram66
private theorem box27919_5_gram64_checked : box27919_5_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram63_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram64_run box27919_5_gram64_left_eq box27919_5_gram64_right_eq box27919_5_gram65_checked box27919_5_gram66_checked

private def box27919_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram63_right.bind (run row27919Orientation.signs 32 0x91a4a1929132a291321092b6a194928382739653945365b2437263529152b281527142515321967021306320321060849283987382739173907380739753764281327032527142714251403153214350213032109783827321735043437132717031))).map Grid.toRows)
private def box27919_5_gram67_run0 : Option (Grid 12) := box27919_5_gram67_run0Rows.map Grid.ofRows
private theorem box27919_5_gram67_run0_eq : (box27919_5_gram63_right.bind (run row27919Orientation.signs 32 0x91a4a1929132a291321092b6a194928382739653945365b2437263529152b281527142515321967021306320321060849283987382739173907380739753764281327032527142714251403153214350213032109783827321735043437132717031)) = box27919_5_gram67_run0 := by decide +kernel

private def box27919_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram67_run0.bind (run row27919Orientation.signs 17 0x91a4a1929132a291321092b6a194928382739653945365b2437263529152b2815271))).map Grid.toRows)
private def box27919_5_gram67_run32 : Option (Grid 12) := box27919_5_gram67_run32Rows.map Grid.ofRows
private theorem box27919_5_gram67_run32_eq : (box27919_5_gram67_run0.bind (run row27919Orientation.signs 17 0x91a4a1929132a291321092b6a194928382739653945365b2437263529152b2815271)) = box27919_5_gram67_run32 := by decide +kernel

private theorem box27919_5_gram67_run : box27919_5_gram63_right.bind (run row27919Orientation.signs 49 0x91a4a1929132a291321092b6a194928382739653945365b2437263529152b281527142515321967021306320321060849283987382739173907380739753764281327032527142714251403153214350213032109783827321735043437132717031) = box27919_5_gram67_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0x91a4a1929132a291321092b6a194928382739653945365b2437263529152b281527142515321967021306320321060849283987382739173907380739753764281327032527142714251403153214350213032109783827321735043437132717031 box27919_5_gram67_run0_eq (box27919_5_gram67_run32_eq)

def box27919_5_gram67 : Tree 12 := .close 49 0x91a4a1929132a291321092b6a194928382739653945365b2437263529152b281527142515321967021306320321060849283987382739173907380739753764281327032527142714251403153214350213032109783827321735043437132717031
private theorem box27919_5_gram67_checked : box27919_5_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram67_run (by decide +kernel)

def box27919_5_gram63 : Tree 12 := .split 18 0x32105021984021303210807340319450435021303210b175b78154714371827132717031 3 7 (77427599344693) box27919_5_gram64 box27919_5_gram67
private theorem box27919_5_gram63_checked : box27919_5_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram62_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram63_run box27919_5_gram63_left_eq box27919_5_gram63_right_eq box27919_5_gram64_checked box27919_5_gram67_checked

private def box27919_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram62_right.bind (run row27919Orientation.signs 8 0x98408471403181738073547143717031))).map Grid.toRows)
private def box27919_5_gram68_run0 : Option (Grid 12) := box27919_5_gram68_run0Rows.map Grid.ofRows
private theorem box27919_5_gram68_run0_eq : (box27919_5_gram62_right.bind (run row27919Orientation.signs 8 0x98408471403181738073547143717031)) = box27919_5_gram68_run0 := by decide +kernel

private theorem box27919_5_gram68_run : box27919_5_gram62_right.bind (run row27919Orientation.signs 8 0x98408471403181738073547143717031) = box27919_5_gram68_run0 :=
  box27919_5_gram68_run0_eq

private def box27919_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram68_run0 0 0 3 7 (77427599344693) false).map Grid.toRows)
private def box27919_5_gram68_left : Option (Grid 12) := box27919_5_gram68_leftRows.map Grid.ofRows
private theorem box27919_5_gram68_left_eq : splitChild? row27919Orientation.signs box27919_5_gram68_run0 0 0 3 7 (77427599344693) false = box27919_5_gram68_left := by decide +kernel

private def box27919_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram68_run0 0 0 3 7 (77427599344693) true).map Grid.toRows)
private def box27919_5_gram68_right : Option (Grid 12) := box27919_5_gram68_rightRows.map Grid.ofRows
private theorem box27919_5_gram68_right_eq : splitChild? row27919Orientation.signs box27919_5_gram68_run0 0 0 3 7 (77427599344693) true = box27919_5_gram68_right := by decide +kernel

private def box27919_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram68_left.bind (run row27919Orientation.signs 16 0xa574a791a394a194857382739173975394535341403132709783817343717031))).map Grid.toRows)
private def box27919_5_gram69_run0 : Option (Grid 12) := box27919_5_gram69_run0Rows.map Grid.ofRows
private theorem box27919_5_gram69_run0_eq : (box27919_5_gram68_left.bind (run row27919Orientation.signs 16 0xa574a791a394a194857382739173975394535341403132709783817343717031)) = box27919_5_gram69_run0 := by decide +kernel

private theorem box27919_5_gram69_run : box27919_5_gram68_left.bind (run row27919Orientation.signs 16 0xa574a791a394a194857382739173975394535341403132709783817343717031) = box27919_5_gram69_run0 :=
  box27919_5_gram69_run0_eq

private def box27919_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram69_run0 0 0 1 7 (-94960812876796) false).map Grid.toRows)
private def box27919_5_gram69_left : Option (Grid 12) := box27919_5_gram69_leftRows.map Grid.ofRows
private theorem box27919_5_gram69_left_eq : splitChild? row27919Orientation.signs box27919_5_gram69_run0 0 0 1 7 (-94960812876796) false = box27919_5_gram69_left := by decide +kernel

private def box27919_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram69_run0 0 0 1 7 (-94960812876796) true).map Grid.toRows)
private def box27919_5_gram69_right : Option (Grid 12) := box27919_5_gram69_rightRows.map Grid.ofRows
private theorem box27919_5_gram69_right_eq : splitChild? row27919Orientation.signs box27919_5_gram69_run0 0 0 1 7 (-94960812876796) true = box27919_5_gram69_right := by decide +kernel

private def box27919_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram69_left.bind (run row27919Orientation.signs 30 0xa53252713271a590213032a5a395a543a0625341a231a0315021327021305287a395a19460849173907380739453a543847154714371827132717031))).map Grid.toRows)
private def box27919_5_gram70_run0 : Option (Grid 12) := box27919_5_gram70_run0Rows.map Grid.ofRows
private theorem box27919_5_gram70_run0_eq : (box27919_5_gram69_left.bind (run row27919Orientation.signs 30 0xa53252713271a590213032a5a395a543a0625341a231a0315021327021305287a395a19460849173907380739453a543847154714371827132717031)) = box27919_5_gram70_run0 := by decide +kernel

private theorem box27919_5_gram70_run : box27919_5_gram69_left.bind (run row27919Orientation.signs 30 0xa53252713271a590213032a5a395a543a0625341a231a0315021327021305287a395a19460849173907380739453a543847154714371827132717031) = box27919_5_gram70_run0 :=
  box27919_5_gram70_run0_eq

def box27919_5_gram70 : Tree 12 := .close 30 0xa53252713271a590213032a5a395a543a0625341a231a0315021327021305287a395a19460849173907380739453a543847154714371827132717031
private theorem box27919_5_gram70_checked : box27919_5_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram70_run (by decide +kernel)

private def box27919_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram69_right.bind (run row27919Orientation.signs 15 0x32a5a395a5935273a543a352534132705287a395a574a543547143717031))).map Grid.toRows)
private def box27919_5_gram71_run0 : Option (Grid 12) := box27919_5_gram71_run0Rows.map Grid.ofRows
private theorem box27919_5_gram71_run0_eq : (box27919_5_gram69_right.bind (run row27919Orientation.signs 15 0x32a5a395a5935273a543a352534132705287a395a574a543547143717031)) = box27919_5_gram71_run0 := by decide +kernel

private theorem box27919_5_gram71_run : box27919_5_gram69_right.bind (run row27919Orientation.signs 15 0x32a5a395a5935273a543a352534132705287a395a574a543547143717031) = box27919_5_gram71_run0 :=
  box27919_5_gram71_run0_eq

def box27919_5_gram71 : Tree 12 := .close 15 0x32a5a395a5935273a543a352534132705287a395a574a543547143717031
private theorem box27919_5_gram71_checked : box27919_5_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram69_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram71_run (by decide +kernel)

def box27919_5_gram69 : Tree 12 := .split 16 0xa574a791a394a194857382739173975394535341403132709783817343717031 1 7 (-94960812876796) box27919_5_gram70 box27919_5_gram71
private theorem box27919_5_gram69_checked : box27919_5_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram69_run box27919_5_gram69_left_eq box27919_5_gram69_right_eq box27919_5_gram70_checked box27919_5_gram71_checked

private def box27919_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram68_right.bind (run row27919Orientation.signs 16 0x8273213032102130321021303210213032102130321021303210534197833271))).map Grid.toRows)
private def box27919_5_gram72_run0 : Option (Grid 12) := box27919_5_gram72_run0Rows.map Grid.ofRows
private theorem box27919_5_gram72_run0_eq : (box27919_5_gram68_right.bind (run row27919Orientation.signs 16 0x8273213032102130321021303210213032102130321021303210534197833271)) = box27919_5_gram72_run0 := by decide +kernel

private theorem box27919_5_gram72_run : box27919_5_gram68_right.bind (run row27919Orientation.signs 16 0x8273213032102130321021303210213032102130321021303210534197833271) = box27919_5_gram72_run0 :=
  box27919_5_gram72_run0_eq

private def box27919_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram72_run0 0 0 1 7 (-94960812876796) false).map Grid.toRows)
private def box27919_5_gram72_left : Option (Grid 12) := box27919_5_gram72_leftRows.map Grid.ofRows
private theorem box27919_5_gram72_left_eq : splitChild? row27919Orientation.signs box27919_5_gram72_run0 0 0 1 7 (-94960812876796) false = box27919_5_gram72_left := by decide +kernel

private def box27919_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram72_run0 0 0 1 7 (-94960812876796) true).map Grid.toRows)
private def box27919_5_gram72_right : Option (Grid 12) := box27919_5_gram72_rightRows.map Grid.ofRows
private theorem box27919_5_gram72_right_eq : splitChild? row27919Orientation.signs box27919_5_gram72_run0 0 0 1 7 (-94960812876796) true = box27919_5_gram72_right := by decide +kernel

private def box27919_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram72_left.bind (run row27919Orientation.signs 32 0xa095a543a592a062a532527150212130321092a5a395a29560849073507397539253a54384715271534140312130a394a5748173807394535471437132717031))).map Grid.toRows)
private def box27919_5_gram73_run0 : Option (Grid 12) := box27919_5_gram73_run0Rows.map Grid.ofRows
private theorem box27919_5_gram73_run0_eq : (box27919_5_gram72_left.bind (run row27919Orientation.signs 32 0xa095a543a592a062a532527150212130321092a5a395a29560849073507397539253a54384715271534140312130a394a5748173807394535471437132717031)) = box27919_5_gram73_run0 := by decide +kernel

private theorem box27919_5_gram73_run : box27919_5_gram72_left.bind (run row27919Orientation.signs 32 0xa095a543a592a062a532527150212130321092a5a395a29560849073507397539253a54384715271534140312130a394a5748173807394535471437132717031) = box27919_5_gram73_run0 :=
  box27919_5_gram73_run0_eq

def box27919_5_gram73 : Tree 12 := .close 32 0xa095a543a592a062a532527150212130321092a5a395a29560849073507397539253a54384715271534140312130a394a5748173807394535471437132717031
private theorem box27919_5_gram73_checked : box27919_5_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram72_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram73_run (by decide +kernel)

private def box27919_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram72_right.bind (run row27919Orientation.signs 32 0x923092a532a5a39590a4a543a062a3525287a395a295608485739073975394539253a5438571847153414031a394a57481738073945354715371437152717031))).map Grid.toRows)
private def box27919_5_gram74_run0 : Option (Grid 12) := box27919_5_gram74_run0Rows.map Grid.ofRows
private theorem box27919_5_gram74_run0_eq : (box27919_5_gram72_right.bind (run row27919Orientation.signs 32 0x923092a532a5a39590a4a543a062a3525287a395a295608485739073975394539253a5438571847153414031a394a57481738073945354715371437152717031)) = box27919_5_gram74_run0 := by decide +kernel

private theorem box27919_5_gram74_run : box27919_5_gram72_right.bind (run row27919Orientation.signs 32 0x923092a532a5a39590a4a543a062a3525287a395a295608485739073975394539253a5438571847153414031a394a57481738073945354715371437152717031) = box27919_5_gram74_run0 :=
  box27919_5_gram74_run0_eq

def box27919_5_gram74 : Tree 12 := .close 32 0x923092a532a5a39590a4a543a062a3525287a395a295608485739073975394539253a5438571847153414031a394a57481738073945354715371437152717031
private theorem box27919_5_gram74_checked : box27919_5_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram74_run (by decide +kernel)

def box27919_5_gram72 : Tree 12 := .split 16 0x8273213032102130321021303210213032102130321021303210534197833271 1 7 (-94960812876796) box27919_5_gram73 box27919_5_gram74
private theorem box27919_5_gram72_checked : box27919_5_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram68_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram72_run box27919_5_gram72_left_eq box27919_5_gram72_right_eq box27919_5_gram73_checked box27919_5_gram74_checked

def box27919_5_gram68 : Tree 12 := .split 8 0x98408471403181738073547143717031 3 7 (77427599344693) box27919_5_gram69 box27919_5_gram72
private theorem box27919_5_gram68_checked : box27919_5_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram62_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram68_run box27919_5_gram68_left_eq box27919_5_gram68_right_eq box27919_5_gram69_checked box27919_5_gram72_checked

def box27919_5_gram62 : Tree 12 := .split 1 0x4350 1 7 (-100805217387497) box27919_5_gram63 box27919_5_gram68
private theorem box27919_5_gram62_checked : box27919_5_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram61_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram62_run box27919_5_gram62_left_eq box27919_5_gram62_right_eq box27919_5_gram63_checked box27919_5_gram68_checked

private def box27919_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram61_right.bind (run row27919Orientation.signs 23 0x21b6b175618261528132b78182736582852173212130612032108273527173212130321021303210213032103271))).map Grid.toRows)
private def box27919_5_gram75_run0 : Option (Grid 12) := box27919_5_gram75_run0Rows.map Grid.ofRows
private theorem box27919_5_gram75_run0_eq : (box27919_5_gram61_right.bind (run row27919Orientation.signs 23 0x21b6b175618261528132b78182736582852173212130612032108273527173212130321021303210213032103271)) = box27919_5_gram75_run0 := by decide +kernel

private theorem box27919_5_gram75_run : box27919_5_gram61_right.bind (run row27919Orientation.signs 23 0x21b6b175618261528132b78182736582852173212130612032108273527173212130321021303210213032103271) = box27919_5_gram75_run0 :=
  box27919_5_gram75_run0_eq

def box27919_5_gram75 : Tree 12 := .close 23 0x21b6b175618261528132b78182736582852173212130612032108273527173212130321021303210213032103271
private theorem box27919_5_gram75_checked : box27919_5_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram75_run (by decide +kernel)

def box27919_5_gram61 : Tree 12 := .split 7 0x8541502121303210547182713271 3 7 (89116408366095) box27919_5_gram62 box27919_5_gram75
theorem box27919_5_gram61_checked : box27919_5_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram61_run box27919_5_gram61_left_eq box27919_5_gram61_right_eq box27919_5_gram62_checked box27919_5_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
