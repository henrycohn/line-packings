module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box14299_14_start : Option (Grid 12) := box14299_14_startRows.map Grid.ofRows
private theorem box14299_14_start_eq : (some (angleStart row14299Pattern row14299Cuts (209329421742506, 209698857649439))) = box14299_14_start := by decide +kernel

private def box14299_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_start.bind (run row14299Orientation.signs 27 0x403121304310321043a1a194917340312130431032109783403198402130431032104031a83021304310a03140318295a09343a14371))).map Grid.toRows)
private def box14299_14_gram0_run0 : Option (Grid 12) := box14299_14_gram0_run0Rows.map Grid.ofRows
private theorem box14299_14_gram0_run0_eq : (box14299_14_start.bind (run row14299Orientation.signs 27 0x403121304310321043a1a194917340312130431032109783403198402130431032104031a83021304310a03140318295a09343a14371)) = box14299_14_gram0_run0 := by decide +kernel

private theorem box14299_14_gram0_run : box14299_14_start.bind (run row14299Orientation.signs 27 0x403121304310321043a1a194917340312130431032109783403198402130431032104031a83021304310a03140318295a09343a14371) = box14299_14_gram0_run0 :=
  box14299_14_gram0_run0_eq

private def box14299_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_14_gram0_run0 0 0 3 11 (-100953424979190) false).map Grid.toRows)
private def box14299_14_gram0_left : Option (Grid 12) := box14299_14_gram0_leftRows.map Grid.ofRows
private theorem box14299_14_gram0_left_eq : splitChild? row14299Orientation.signs box14299_14_gram0_run0 0 0 3 11 (-100953424979190) false = box14299_14_gram0_left := by decide +kernel

private def box14299_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_14_gram0_run0 0 0 3 11 (-100953424979190) true).map Grid.toRows)
private def box14299_14_gram0_right : Option (Grid 12) := box14299_14_gram0_rightRows.map Grid.ofRows
private theorem box14299_14_gram0_right_eq : splitChild? row14299Orientation.signs box14299_14_gram0_run0 0 0 3 11 (-100953424979190) true = box14299_14_gram0_right := by decide +kernel

private def box14299_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram0_left.bind (run row14299Orientation.signs 32 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a29072307130b097a895a19487b390b370b3819397839173b0738073a08198b0a590b390b930a895a19487b390b3819397839173b0738073a081a84198b0a590b390a19487b390b3819397839173b0738073a081a84198b0b39087b390b381939783b07398b0b390a19490b3b073b3909173b073b390b097b09370939783b0739840))).map Grid.toRows)
private def box14299_14_gram1_run0 : Option (Grid 12) := box14299_14_gram1_run0Rows.map Grid.ofRows
private theorem box14299_14_gram1_run0_eq : (box14299_14_gram0_left.bind (run row14299Orientation.signs 32 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a29072307130b097a895a19487b390b370b3819397839173b0738073a08198b0a590b390b930a895a19487b390b3819397839173b0738073a081a84198b0a590b390a19487b390b3819397839173b0738073a081a84198b0b39087b390b381939783b07398b0b390a19490b3b073b3909173b073b390b097b09370939783b0739840)) = box14299_14_gram1_run0 := by decide +kernel

private def box14299_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram1_run0.bind (run row14299Orientation.signs 32 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a29072307130b097a895a19487b390b370b3819397839173b0738073a08198b0a590b390b930a895a19487b390b3819397839173b0738073a081a84198b0a590b390))).map Grid.toRows)
private def box14299_14_gram1_run32 : Option (Grid 12) := box14299_14_gram1_run32Rows.map Grid.ofRows
private theorem box14299_14_gram1_run32_eq : (box14299_14_gram1_run0.bind (run row14299Orientation.signs 32 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a29072307130b097a895a19487b390b370b3819397839173b0738073a08198b0a590b390b930a895a19487b390b3819397839173b0738073a081a84198b0a590b390)) = box14299_14_gram1_run32 := by decide +kernel

private def box14299_14_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram1_run32.bind (run row14299Orientation.signs 25 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a290))).map Grid.toRows)
private def box14299_14_gram1_run64 : Option (Grid 12) := box14299_14_gram1_run64Rows.map Grid.ofRows
private theorem box14299_14_gram1_run64_eq : (box14299_14_gram1_run32.bind (run row14299Orientation.signs 25 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a290)) = box14299_14_gram1_run64 := by decide +kernel

private theorem box14299_14_gram1_run : box14299_14_gram0_left.bind (run row14299Orientation.signs 89 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a29072307130b097a895a19487b390b370b3819397839173b0738073a08198b0a590b390b930a895a19487b390b3819397839173b0738073a081a84198b0a590b390a19487b390b3819397839173b0738073a081a84198b0b39087b390b381939783b07398b0b390a19490b3b073b3909173b073b390b097b09370939783b0739840) = box14299_14_gram1_run64 :=
  run_from_eq row14299Orientation.signs 32 57 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a29072307130b097a895a19487b390b370b3819397839173b0738073a08198b0a590b390b930a895a19487b390b3819397839173b0738073a081a84198b0a590b390a19487b390b3819397839173b0738073a081a84198b0b39087b390b381939783b07398b0b390a19490b3b073b3909173b073b390b097b09370939783b0739840 box14299_14_gram1_run0_eq (run_from_eq row14299Orientation.signs 32 25 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a29072307130b097a895a19487b390b370b3819397839173b0738073a08198b0a590b390b930a895a19487b390b3819397839173b0738073a081a84198b0a590b390 box14299_14_gram1_run32_eq (box14299_14_gram1_run64_eq))

def box14299_14_gram1 : Tree 12 := .close 89 0x72a1a781a731a231a32171302130321021a872a6a276a895a19487b370b381939173a781a871a731873198b0a590b390a29072307130b097a895a19487b390b370b3819397839173b0738073a08198b0a590b390b930a895a19487b390b3819397839173b0738073a081a84198b0a590b390a19487b390b3819397839173b0738073a081a84198b0b39087b390b381939783b07398b0b390a19490b3b073b3909173b073b390b097b09370939783b0739840
private theorem box14299_14_gram1_checked : box14299_14_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box14299_14_gram1_run (by decide +kernel)

private def box14299_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram0_right.bind (run row14299Orientation.signs 11 0x4031431043a140314310a19491734031978398404310))).map Grid.toRows)
private def box14299_14_gram2_run0 : Option (Grid 12) := box14299_14_gram2_run0Rows.map Grid.ofRows
private theorem box14299_14_gram2_run0_eq : (box14299_14_gram0_right.bind (run row14299Orientation.signs 11 0x4031431043a140314310a19491734031978398404310)) = box14299_14_gram2_run0 := by decide +kernel

private theorem box14299_14_gram2_run : box14299_14_gram0_right.bind (run row14299Orientation.signs 11 0x4031431043a140314310a19491734031978398404310) = box14299_14_gram2_run0 :=
  box14299_14_gram2_run0_eq

private def box14299_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_14_gram2_run0 0 0 3 4 (99114034064966) false).map Grid.toRows)
private def box14299_14_gram2_left : Option (Grid 12) := box14299_14_gram2_leftRows.map Grid.ofRows
private theorem box14299_14_gram2_left_eq : splitChild? row14299Orientation.signs box14299_14_gram2_run0 0 0 3 4 (99114034064966) false = box14299_14_gram2_left := by decide +kernel

private def box14299_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_14_gram2_run0 0 0 3 4 (99114034064966) true).map Grid.toRows)
private def box14299_14_gram2_right : Option (Grid 12) := box14299_14_gram2_rightRows.map Grid.ofRows
private theorem box14299_14_gram2_right_eq : splitChild? row14299Orientation.signs box14299_14_gram2_run0 0 0 3 4 (99114034064966) true = box14299_14_gram2_right := by decide +kernel

private def box14299_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram2_left.bind (run row14299Orientation.signs 4 0x5398984040315394))).map Grid.toRows)
private def box14299_14_gram3_run0 : Option (Grid 12) := box14299_14_gram3_run0Rows.map Grid.ofRows
private theorem box14299_14_gram3_run0_eq : (box14299_14_gram2_left.bind (run row14299Orientation.signs 4 0x5398984040315394)) = box14299_14_gram3_run0 := by decide +kernel

private theorem box14299_14_gram3_run : box14299_14_gram2_left.bind (run row14299Orientation.signs 4 0x5398984040315394) = box14299_14_gram3_run0 :=
  box14299_14_gram3_run0_eq

private def box14299_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_14_gram3_run0 0 0 3 11 (-65414898466396) false).map Grid.toRows)
private def box14299_14_gram3_left : Option (Grid 12) := box14299_14_gram3_leftRows.map Grid.ofRows
private theorem box14299_14_gram3_left_eq : splitChild? row14299Orientation.signs box14299_14_gram3_run0 0 0 3 11 (-65414898466396) false = box14299_14_gram3_left := by decide +kernel

private def box14299_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_14_gram3_run0 0 0 3 11 (-65414898466396) true).map Grid.toRows)
private def box14299_14_gram3_right : Option (Grid 12) := box14299_14_gram3_rightRows.map Grid.ofRows
private theorem box14299_14_gram3_right_eq : splitChild? row14299Orientation.signs box14299_14_gram3_run0 0 0 3 11 (-65414898466396) true = box14299_14_gram3_right := by decide +kernel

private def box14299_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram3_left.bind (run row14299Orientation.signs 2 0x87b3b073))).map Grid.toRows)
private def box14299_14_gram4_run0 : Option (Grid 12) := box14299_14_gram4_run0Rows.map Grid.ofRows
private theorem box14299_14_gram4_run0_eq : (box14299_14_gram3_left.bind (run row14299Orientation.signs 2 0x87b3b073)) = box14299_14_gram4_run0 := by decide +kernel

private theorem box14299_14_gram4_run : box14299_14_gram3_left.bind (run row14299Orientation.signs 2 0x87b3b073) = box14299_14_gram4_run0 :=
  box14299_14_gram4_run0_eq

private def box14299_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_14_gram4_run0 0 0 3 4 (80398982717997) false).map Grid.toRows)
private def box14299_14_gram4_left : Option (Grid 12) := box14299_14_gram4_leftRows.map Grid.ofRows
private theorem box14299_14_gram4_left_eq : splitChild? row14299Orientation.signs box14299_14_gram4_run0 0 0 3 4 (80398982717997) false = box14299_14_gram4_left := by decide +kernel

private def box14299_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_14_gram4_run0 0 0 3 4 (80398982717997) true).map Grid.toRows)
private def box14299_14_gram4_right : Option (Grid 12) := box14299_14_gram4_rightRows.map Grid.ofRows
private theorem box14299_14_gram4_right_eq : splitChild? row14299Orientation.signs box14299_14_gram4_run0 0 0 3 4 (80398982717997) true = box14299_14_gram4_right := by decide +kernel

private def box14299_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram4_left.bind (run row14299Orientation.signs 32 0xa062a271a761a03161806130213063ba60ba60b961a896b786b761b7b6a7b6976397329772a6a276a895b1a4a19481a38093a7839783a583ba439843914343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b0439043a341))).map Grid.toRows)
private def box14299_14_gram5_run0 : Option (Grid 12) := box14299_14_gram5_run0Rows.map Grid.ofRows
private theorem box14299_14_gram5_run0_eq : (box14299_14_gram4_left.bind (run row14299Orientation.signs 32 0xa062a271a761a03161806130213063ba60ba60b961a896b786b761b7b6a7b6976397329772a6a276a895b1a4a19481a38093a7839783a583ba439843914343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b0439043a341)) = box14299_14_gram5_run0 := by decide +kernel

private def box14299_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram5_run0.bind (run row14299Orientation.signs 16 0xa062a271a761a03161806130213063ba60ba60b961a896b786b761b7b6a7b697))).map Grid.toRows)
private def box14299_14_gram5_run32 : Option (Grid 12) := box14299_14_gram5_run32Rows.map Grid.ofRows
private theorem box14299_14_gram5_run32_eq : (box14299_14_gram5_run0.bind (run row14299Orientation.signs 16 0xa062a271a761a03161806130213063ba60ba60b961a896b786b761b7b6a7b697)) = box14299_14_gram5_run32 := by decide +kernel

private theorem box14299_14_gram5_run : box14299_14_gram4_left.bind (run row14299Orientation.signs 48 0xa062a271a761a03161806130213063ba60ba60b961a896b786b761b7b6a7b6976397329772a6a276a895b1a4a19481a38093a7839783a583ba439843914343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b0439043a341) = box14299_14_gram5_run32 :=
  run_from_eq row14299Orientation.signs 32 16 0xa062a271a761a03161806130213063ba60ba60b961a896b786b761b7b6a7b6976397329772a6a276a895b1a4a19481a38093a7839783a583ba439843914343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b0439043a341 box14299_14_gram5_run0_eq (box14299_14_gram5_run32_eq)

def box14299_14_gram5 : Tree 12 := .close 48 0xa062a271a761a03161806130213063ba60ba60b961a896b786b761b7b6a7b6976397329772a6a276a895b1a4a19481a38093a7839783a583ba439843914343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b0439043a341
private theorem box14299_14_gram5_checked : box14299_14_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box14299_14_gram5_run (by decide +kernel)

private def box14299_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram4_right.bind (run row14299Orientation.signs 21 0xa076607272a6a231327072a6a783a731a231a8307230a895a394a194a09470839843a543914380434031))).map Grid.toRows)
private def box14299_14_gram6_run0 : Option (Grid 12) := box14299_14_gram6_run0Rows.map Grid.ofRows
private theorem box14299_14_gram6_run0_eq : (box14299_14_gram4_right.bind (run row14299Orientation.signs 21 0xa076607272a6a231327072a6a783a731a231a8307230a895a394a194a09470839843a543914380434031)) = box14299_14_gram6_run0 := by decide +kernel

private theorem box14299_14_gram6_run : box14299_14_gram4_right.bind (run row14299Orientation.signs 21 0xa076607272a6a231327072a6a783a731a231a8307230a895a394a194a09470839843a543914380434031) = box14299_14_gram6_run0 :=
  box14299_14_gram6_run0_eq

def box14299_14_gram6 : Tree 12 := .close 21 0xa076607272a6a231327072a6a783a731a231a8307230a895a394a194a09470839843a543914380434031
private theorem box14299_14_gram6_checked : box14299_14_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_14_gram6_run (by decide +kernel)

def box14299_14_gram4 : Tree 12 := .split 2 0x87b3b073 3 4 (80398982717997) box14299_14_gram5 box14299_14_gram6
private theorem box14299_14_gram4_checked : box14299_14_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box14299_14_gram4_run box14299_14_gram4_left_eq box14299_14_gram4_right_eq box14299_14_gram5_checked box14299_14_gram6_checked

private def box14299_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram3_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_14_gram7_run0 : Option (Grid 12) := box14299_14_gram7_run0Rows.map Grid.ofRows
private theorem box14299_14_gram7_run0_eq : (box14299_14_gram3_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_14_gram7_run0 := by decide +kernel

private theorem box14299_14_gram7_run : box14299_14_gram3_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_14_gram7_run0 :=
  box14299_14_gram7_run0_eq

def box14299_14_gram7 : Tree 12 := .close 1 0x87b3
private theorem box14299_14_gram7_checked : box14299_14_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box14299_14_gram7_run (by decide +kernel)

def box14299_14_gram3 : Tree 12 := .split 4 0x5398984040315394 3 11 (-65414898466396) box14299_14_gram4 box14299_14_gram7
private theorem box14299_14_gram3_checked : box14299_14_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box14299_14_gram3_run box14299_14_gram3_left_eq box14299_14_gram3_right_eq box14299_14_gram4_checked box14299_14_gram7_checked

private def box14299_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_14_gram2_right.bind (run row14299Orientation.signs 27 0x805282a1a871a841a7317130a276a19450848193a7837083a8439843914380434031a830843072304310a394a0947083804340314310))).map Grid.toRows)
private def box14299_14_gram8_run0 : Option (Grid 12) := box14299_14_gram8_run0Rows.map Grid.ofRows
private theorem box14299_14_gram8_run0_eq : (box14299_14_gram2_right.bind (run row14299Orientation.signs 27 0x805282a1a871a841a7317130a276a19450848193a7837083a8439843914380434031a830843072304310a394a0947083804340314310)) = box14299_14_gram8_run0 := by decide +kernel

private theorem box14299_14_gram8_run : box14299_14_gram2_right.bind (run row14299Orientation.signs 27 0x805282a1a871a841a7317130a276a19450848193a7837083a8439843914380434031a830843072304310a394a0947083804340314310) = box14299_14_gram8_run0 :=
  box14299_14_gram8_run0_eq

def box14299_14_gram8 : Tree 12 := .close 27 0x805282a1a871a841a7317130a276a19450848193a7837083a8439843914380434031a830843072304310a394a0947083804340314310
private theorem box14299_14_gram8_checked : box14299_14_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box14299_14_gram8_run (by decide +kernel)

def box14299_14_gram2 : Tree 12 := .split 11 0x4031431043a140314310a19491734031978398404310 3 4 (99114034064966) box14299_14_gram3 box14299_14_gram8
private theorem box14299_14_gram2_checked : box14299_14_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_14_gram2_run box14299_14_gram2_left_eq box14299_14_gram2_right_eq box14299_14_gram3_checked box14299_14_gram8_checked

def box14299_14_gram0 : Tree 12 := .split 27 0x403121304310321043a1a194917340312130431032109783403198402130431032104031a83021304310a03140318295a09343a14371 3 11 (-100953424979190) box14299_14_gram1 box14299_14_gram2
private theorem box14299_14_gram0_checked : box14299_14_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_14_start = true :=
  Tree.checkToFrom_split_eq box14299_14_gram0_run box14299_14_gram0_left_eq box14299_14_gram0_right_eq box14299_14_gram1_checked box14299_14_gram2_checked

def box14299_14 : CoherenceTree 12 := .box box14299_14_gram0

theorem box14299_14_checked : box14299_14.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box14299_14_gram0)
    box14299_14_start_eq box14299_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
