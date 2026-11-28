module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box04.Bounds

/-! # Gram checks for row 27758 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_4_gram46_run : box27758_4_gram20_right.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram20_right :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram20_right

private def box27758_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram20_right 0 0 4 6 (-68282247473650) false).map Grid.toRows)
private def box27758_4_gram46_left : Option (Grid 12) := box27758_4_gram46_leftRows.map Grid.ofRows
private theorem box27758_4_gram46_left_eq : splitChild? row27758Orientation.signs box27758_4_gram20_right 0 0 4 6 (-68282247473650) false = box27758_4_gram46_left := by decide +kernel

private def box27758_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram20_right 0 0 4 6 (-68282247473650) true).map Grid.toRows)
private def box27758_4_gram46_right : Option (Grid 12) := box27758_4_gram46_rightRows.map Grid.ofRows
private theorem box27758_4_gram46_right_eq : splitChild? row27758Orientation.signs box27758_4_gram20_right 0 0 4 6 (-68282247473650) true = box27758_4_gram46_right := by decide +kernel

private theorem box27758_4_gram47_run : box27758_4_gram46_left.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram46_left :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram46_left

private def box27758_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram46_left 0 0 1 9 (166230412370487) false).map Grid.toRows)
private def box27758_4_gram47_left : Option (Grid 12) := box27758_4_gram47_leftRows.map Grid.ofRows
private theorem box27758_4_gram47_left_eq : splitChild? row27758Orientation.signs box27758_4_gram46_left 0 0 1 9 (166230412370487) false = box27758_4_gram47_left := by decide +kernel

private def box27758_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram46_left 0 0 1 9 (166230412370487) true).map Grid.toRows)
private def box27758_4_gram47_right : Option (Grid 12) := box27758_4_gram47_rightRows.map Grid.ofRows
private theorem box27758_4_gram47_right_eq : splitChild? row27758Orientation.signs box27758_4_gram46_left 0 0 1 9 (166230412370487) true = box27758_4_gram47_right := by decide +kernel

private def box27758_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram47_left.bind (run row27758Orientation.signs 2 0x43818193))).map Grid.toRows)
private def box27758_4_gram48_run0 : Option (Grid 12) := box27758_4_gram48_run0Rows.map Grid.ofRows
private theorem box27758_4_gram48_run0_eq : (box27758_4_gram47_left.bind (run row27758Orientation.signs 2 0x43818193)) = box27758_4_gram48_run0 := by decide +kernel

private theorem box27758_4_gram48_run : box27758_4_gram47_left.bind (run row27758Orientation.signs 2 0x43818193) = box27758_4_gram48_run0 :=
  box27758_4_gram48_run0_eq

private def box27758_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram48_run0 0 0 4 6 (-91174383340238) false).map Grid.toRows)
private def box27758_4_gram48_left : Option (Grid 12) := box27758_4_gram48_leftRows.map Grid.ofRows
private theorem box27758_4_gram48_left_eq : splitChild? row27758Orientation.signs box27758_4_gram48_run0 0 0 4 6 (-91174383340238) false = box27758_4_gram48_left := by decide +kernel

private def box27758_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram48_run0 0 0 4 6 (-91174383340238) true).map Grid.toRows)
private def box27758_4_gram48_right : Option (Grid 12) := box27758_4_gram48_rightRows.map Grid.ofRows
private theorem box27758_4_gram48_right_eq : splitChild? row27758Orientation.signs box27758_4_gram48_run0 0 0 4 6 (-91174383340238) true = box27758_4_gram48_right := by decide +kernel

private theorem box27758_4_gram49_run : box27758_4_gram48_left.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram48_left :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram48_left

private def box27758_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram48_left 0 0 1 9 (146528087219142) false).map Grid.toRows)
private def box27758_4_gram49_left : Option (Grid 12) := box27758_4_gram49_leftRows.map Grid.ofRows
private theorem box27758_4_gram49_left_eq : splitChild? row27758Orientation.signs box27758_4_gram48_left 0 0 1 9 (146528087219142) false = box27758_4_gram49_left := by decide +kernel

private def box27758_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram48_left 0 0 1 9 (146528087219142) true).map Grid.toRows)
private def box27758_4_gram49_right : Option (Grid 12) := box27758_4_gram49_rightRows.map Grid.ofRows
private theorem box27758_4_gram49_right_eq : splitChild? row27758Orientation.signs box27758_4_gram48_left 0 0 1 9 (146528087219142) true = box27758_4_gram49_right := by decide +kernel

private def box27758_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram49_left.bind (run row27758Orientation.signs 24 0x70547594b584976485935341403176218490216076206094438170818741803140316194819380434391509195419031))).map Grid.toRows)
private def box27758_4_gram50_run0 : Option (Grid 12) := box27758_4_gram50_run0Rows.map Grid.ofRows
private theorem box27758_4_gram50_run0_eq : (box27758_4_gram49_left.bind (run row27758Orientation.signs 24 0x70547594b584976485935341403176218490216076206094438170818741803140316194819380434391509195419031)) = box27758_4_gram50_run0 := by decide +kernel

private theorem box27758_4_gram50_run : box27758_4_gram49_left.bind (run row27758Orientation.signs 24 0x70547594b584976485935341403176218490216076206094438170818741803140316194819380434391509195419031) = box27758_4_gram50_run0 :=
  box27758_4_gram50_run0_eq

private def box27758_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram50_run0 0 0 4 6 (-102620451273532) false).map Grid.toRows)
private def box27758_4_gram50_left : Option (Grid 12) := box27758_4_gram50_leftRows.map Grid.ofRows
private theorem box27758_4_gram50_left_eq : splitChild? row27758Orientation.signs box27758_4_gram50_run0 0 0 4 6 (-102620451273532) false = box27758_4_gram50_left := by decide +kernel

private def box27758_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram50_run0 0 0 4 6 (-102620451273532) true).map Grid.toRows)
private def box27758_4_gram50_right : Option (Grid 12) := box27758_4_gram50_rightRows.map Grid.ofRows
private theorem box27758_4_gram50_right_eq : splitChild? row27758Orientation.signs box27758_4_gram50_run0 0 0 4 6 (-102620451273532) true = box27758_4_gram50_right := by decide +kernel

private def box27758_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram50_left.bind (run row27758Orientation.signs 6 0x761060727062764161946094))).map Grid.toRows)
private def box27758_4_gram51_run0 : Option (Grid 12) := box27758_4_gram51_run0Rows.map Grid.ofRows
private theorem box27758_4_gram51_run0_eq : (box27758_4_gram50_left.bind (run row27758Orientation.signs 6 0x761060727062764161946094)) = box27758_4_gram51_run0 := by decide +kernel

private theorem box27758_4_gram51_run : box27758_4_gram50_left.bind (run row27758Orientation.signs 6 0x761060727062764161946094) = box27758_4_gram51_run0 :=
  box27758_4_gram51_run0_eq

def box27758_4_gram51 : Tree 12 := .close 6 0x761060727062764161946094
private theorem box27758_4_gram51_checked : box27758_4_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram51_run (by decide +kernel)

private def box27758_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram50_right.bind (run row27758Orientation.signs 26 0x8541849085bab5848043845185baa861a841a450a1656574a461a06175417621a165719465749764a06286417621216061946094))).map Grid.toRows)
private def box27758_4_gram52_run0 : Option (Grid 12) := box27758_4_gram52_run0Rows.map Grid.ofRows
private theorem box27758_4_gram52_run0_eq : (box27758_4_gram50_right.bind (run row27758Orientation.signs 26 0x8541849085bab5848043845185baa861a841a450a1656574a461a06175417621a165719465749764a06286417621216061946094)) = box27758_4_gram52_run0 := by decide +kernel

private theorem box27758_4_gram52_run : box27758_4_gram50_right.bind (run row27758Orientation.signs 26 0x8541849085bab5848043845185baa861a841a450a1656574a461a06175417621a165719465749764a06286417621216061946094) = box27758_4_gram52_run0 :=
  box27758_4_gram52_run0_eq

def box27758_4_gram52 : Tree 12 := .close 26 0x8541849085bab5848043845185baa861a841a450a1656574a461a06175417621a165719465749764a06286417621216061946094
private theorem box27758_4_gram52_checked : box27758_4_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram52_run (by decide +kernel)

def box27758_4_gram50 : Tree 12 := .split 24 0x70547594b584976485935341403176218490216076206094438170818741803140316194819380434391509195419031 4 6 (-102620451273532) box27758_4_gram51 box27758_4_gram52
private theorem box27758_4_gram50_checked : box27758_4_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram50_run box27758_4_gram50_left_eq box27758_4_gram50_right_eq box27758_4_gram51_checked box27758_4_gram52_checked

private def box27758_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram49_right.bind (run row27758Orientation.signs 32 0x81b7b187b1a5a165657487647164b593b193a18286718271a26182617621b9802180b398a165b9846574b083826176218490b48021608640b3986094b9847584b1846543408153418490b48082307620b083b072706243817081408187418541803161946094849381934391809195419031))).map Grid.toRows)
private def box27758_4_gram53_run0 : Option (Grid 12) := box27758_4_gram53_run0Rows.map Grid.ofRows
private theorem box27758_4_gram53_run0_eq : (box27758_4_gram49_right.bind (run row27758Orientation.signs 32 0x81b7b187b1a5a165657487647164b593b193a18286718271a26182617621b9802180b398a165b9846574b083826176218490b48021608640b3986094b9847584b1846543408153418490b48082307620b083b072706243817081408187418541803161946094849381934391809195419031)) = box27758_4_gram53_run0 := by decide +kernel

private def box27758_4_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram53_run0.bind (run row27758Orientation.signs 25 0x81b7b187b1a5a165657487647164b593b193a18286718271a26182617621b9802180b398a165b9846574b083826176218490))).map Grid.toRows)
private def box27758_4_gram53_run32 : Option (Grid 12) := box27758_4_gram53_run32Rows.map Grid.ofRows
private theorem box27758_4_gram53_run32_eq : (box27758_4_gram53_run0.bind (run row27758Orientation.signs 25 0x81b7b187b1a5a165657487647164b593b193a18286718271a26182617621b9802180b398a165b9846574b083826176218490)) = box27758_4_gram53_run32 := by decide +kernel

private theorem box27758_4_gram53_run : box27758_4_gram49_right.bind (run row27758Orientation.signs 57 0x81b7b187b1a5a165657487647164b593b193a18286718271a26182617621b9802180b398a165b9846574b083826176218490b48021608640b3986094b9847584b1846543408153418490b48082307620b083b072706243817081408187418541803161946094849381934391809195419031) = box27758_4_gram53_run32 :=
  run_from_eq row27758Orientation.signs 32 25 0x81b7b187b1a5a165657487647164b593b193a18286718271a26182617621b9802180b398a165b9846574b083826176218490b48021608640b3986094b9847584b1846543408153418490b48082307620b083b072706243817081408187418541803161946094849381934391809195419031 box27758_4_gram53_run0_eq (box27758_4_gram53_run32_eq)

def box27758_4_gram53 : Tree 12 := .close 57 0x81b7b187b1a5a165657487647164b593b193a18286718271a26182617621b9802180b398a165b9846574b083826176218490b48021608640b3986094b9847584b1846543408153418490b48082307620b083b072706243817081408187418541803161946094849381934391809195419031
private theorem box27758_4_gram53_checked : box27758_4_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram53_run (by decide +kernel)

def box27758_4_gram49 : Tree 12 := .split 0 0x0 1 9 (146528087219142) box27758_4_gram50 box27758_4_gram53
private theorem box27758_4_gram49_checked : box27758_4_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram49_run box27758_4_gram49_left_eq box27758_4_gram49_right_eq box27758_4_gram50_checked box27758_4_gram53_checked

private theorem box27758_4_gram54_run : box27758_4_gram48_right.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram48_right :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram48_right

private def box27758_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram48_right 0 0 1 9 (146528087219142) false).map Grid.toRows)
private def box27758_4_gram54_left : Option (Grid 12) := box27758_4_gram54_leftRows.map Grid.ofRows
private theorem box27758_4_gram54_left_eq : splitChild? row27758Orientation.signs box27758_4_gram48_right 0 0 1 9 (146528087219142) false = box27758_4_gram54_left := by decide +kernel

private def box27758_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram48_right 0 0 1 9 (146528087219142) true).map Grid.toRows)
private def box27758_4_gram54_right : Option (Grid 12) := box27758_4_gram54_rightRows.map Grid.ofRows
private theorem box27758_4_gram54_right_eq : splitChild? row27758Orientation.signs box27758_4_gram48_right 0 0 1 9 (146528087219142) true = box27758_4_gram54_right := by decide +kernel

private def box27758_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram54_left.bind (run row27758Orientation.signs 17 0x8490b584859353414031823080434381708187418031819343918091509195419031))).map Grid.toRows)
private def box27758_4_gram55_run0 : Option (Grid 12) := box27758_4_gram55_run0Rows.map Grid.ofRows
private theorem box27758_4_gram55_run0_eq : (box27758_4_gram54_left.bind (run row27758Orientation.signs 17 0x8490b584859353414031823080434381708187418031819343918091509195419031)) = box27758_4_gram55_run0 := by decide +kernel

private theorem box27758_4_gram55_run : box27758_4_gram54_left.bind (run row27758Orientation.signs 17 0x8490b584859353414031823080434381708187418031819343918091509195419031) = box27758_4_gram55_run0 :=
  box27758_4_gram55_run0_eq

private def box27758_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram55_run0 0 0 4 6 (-79728315406944) false).map Grid.toRows)
private def box27758_4_gram55_left : Option (Grid 12) := box27758_4_gram55_leftRows.map Grid.ofRows
private theorem box27758_4_gram55_left_eq : splitChild? row27758Orientation.signs box27758_4_gram55_run0 0 0 4 6 (-79728315406944) false = box27758_4_gram55_left := by decide +kernel

private def box27758_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram55_run0 0 0 4 6 (-79728315406944) true).map Grid.toRows)
private def box27758_4_gram55_right : Option (Grid 12) := box27758_4_gram55_rightRows.map Grid.ofRows
private theorem box27758_4_gram55_right_eq : splitChild? row27758Orientation.signs box27758_4_gram55_run0 0 0 4 6 (-79728315406944) true = box27758_4_gram55_right := by decide +kernel

private def box27758_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram55_left.bind (run row27758Orientation.signs 25 0x319881949184845185baa861a8218271a261a165719465749764876476217594719497648261864176212160762061946094))).map Grid.toRows)
private def box27758_4_gram56_run0 : Option (Grid 12) := box27758_4_gram56_run0Rows.map Grid.ofRows
private theorem box27758_4_gram56_run0_eq : (box27758_4_gram55_left.bind (run row27758Orientation.signs 25 0x319881949184845185baa861a8218271a261a165719465749764876476217594719497648261864176212160762061946094)) = box27758_4_gram56_run0 := by decide +kernel

private theorem box27758_4_gram56_run : box27758_4_gram55_left.bind (run row27758Orientation.signs 25 0x319881949184845185baa861a8218271a261a165719465749764876476217594719497648261864176212160762061946094) = box27758_4_gram56_run0 :=
  box27758_4_gram56_run0_eq

def box27758_4_gram56 : Tree 12 := .close 25 0x319881949184845185baa861a8218271a261a165719465749764876476217594719497648261864176212160762061946094
private theorem box27758_4_gram56_checked : box27758_4_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram56_run (by decide +kernel)

private def box27758_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram55_right.bind (run row27758Orientation.signs 15 0x9184845185baa861a896a950a061a1656593a06286416541639461946094))).map Grid.toRows)
private def box27758_4_gram57_run0 : Option (Grid 12) := box27758_4_gram57_run0Rows.map Grid.ofRows
private theorem box27758_4_gram57_run0_eq : (box27758_4_gram55_right.bind (run row27758Orientation.signs 15 0x9184845185baa861a896a950a061a1656593a06286416541639461946094)) = box27758_4_gram57_run0 := by decide +kernel

private theorem box27758_4_gram57_run : box27758_4_gram55_right.bind (run row27758Orientation.signs 15 0x9184845185baa861a896a950a061a1656593a06286416541639461946094) = box27758_4_gram57_run0 :=
  box27758_4_gram57_run0_eq

def box27758_4_gram57 : Tree 12 := .close 15 0x9184845185baa861a896a950a061a1656593a06286416541639461946094
private theorem box27758_4_gram57_checked : box27758_4_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram57_run (by decide +kernel)

def box27758_4_gram55 : Tree 12 := .split 17 0x8490b584859353414031823080434381708187418031819343918091509195419031 4 6 (-79728315406944) box27758_4_gram56 box27758_4_gram57
private theorem box27758_4_gram55_checked : box27758_4_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram55_run box27758_4_gram55_left_eq box27758_4_gram55_right_eq box27758_4_gram56_checked box27758_4_gram57_checked

private def box27758_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram54_right.bind (run row27758Orientation.signs 29 0x41a5a1828271a26182612180826121608230a1656094618460846593654343814081874186415341803184906394619481938043439195419031))).map Grid.toRows)
private def box27758_4_gram58_run0 : Option (Grid 12) := box27758_4_gram58_run0Rows.map Grid.ofRows
private theorem box27758_4_gram58_run0_eq : (box27758_4_gram54_right.bind (run row27758Orientation.signs 29 0x41a5a1828271a26182612180826121608230a1656094618460846593654343814081874186415341803184906394619481938043439195419031)) = box27758_4_gram58_run0 := by decide +kernel

private theorem box27758_4_gram58_run : box27758_4_gram54_right.bind (run row27758Orientation.signs 29 0x41a5a1828271a26182612180826121608230a1656094618460846593654343814081874186415341803184906394619481938043439195419031) = box27758_4_gram58_run0 :=
  box27758_4_gram58_run0_eq

def box27758_4_gram58 : Tree 12 := .close 29 0x41a5a1828271a26182612180826121608230a1656094618460846593654343814081874186415341803184906394619481938043439195419031
private theorem box27758_4_gram58_checked : box27758_4_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram58_run (by decide +kernel)

def box27758_4_gram54 : Tree 12 := .split 0 0x0 1 9 (146528087219142) box27758_4_gram55 box27758_4_gram58
private theorem box27758_4_gram54_checked : box27758_4_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram48_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram54_run box27758_4_gram54_left_eq box27758_4_gram54_right_eq box27758_4_gram55_checked box27758_4_gram58_checked

def box27758_4_gram48 : Tree 12 := .split 2 0x43818193 4 6 (-91174383340238) box27758_4_gram49 box27758_4_gram54
private theorem box27758_4_gram48_checked : box27758_4_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram47_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram48_run box27758_4_gram48_left_eq box27758_4_gram48_right_eq box27758_4_gram49_checked box27758_4_gram54_checked

private def box27758_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram47_right.bind (run row27758Orientation.signs 11 0x43814081849040818031619481934391809195419031))).map Grid.toRows)
private def box27758_4_gram59_run0 : Option (Grid 12) := box27758_4_gram59_run0Rows.map Grid.ofRows
private theorem box27758_4_gram59_run0_eq : (box27758_4_gram47_right.bind (run row27758Orientation.signs 11 0x43814081849040818031619481934391809195419031)) = box27758_4_gram59_run0 := by decide +kernel

private theorem box27758_4_gram59_run : box27758_4_gram47_right.bind (run row27758Orientation.signs 11 0x43814081849040818031619481934391809195419031) = box27758_4_gram59_run0 :=
  box27758_4_gram59_run0_eq

private def box27758_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram59_run0 0 0 4 6 (-91174383340238) false).map Grid.toRows)
private def box27758_4_gram59_left : Option (Grid 12) := box27758_4_gram59_leftRows.map Grid.ofRows
private theorem box27758_4_gram59_left_eq : splitChild? row27758Orientation.signs box27758_4_gram59_run0 0 0 4 6 (-91174383340238) false = box27758_4_gram59_left := by decide +kernel

private def box27758_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram59_run0 0 0 4 6 (-91174383340238) true).map Grid.toRows)
private def box27758_4_gram59_right : Option (Grid 12) := box27758_4_gram59_rightRows.map Grid.ofRows
private theorem box27758_4_gram59_right_eq : splitChild? row27758Orientation.signs box27758_4_gram59_run0 0 0 4 6 (-91174383340238) true = box27758_4_gram59_right := by decide +kernel

private def box27758_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram59_left.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_4_gram60_run0 : Option (Grid 12) := box27758_4_gram60_run0Rows.map Grid.ofRows
private theorem box27758_4_gram60_run0_eq : (box27758_4_gram59_left.bind (run row27758Orientation.signs 1 0x6194)) = box27758_4_gram60_run0 := by decide +kernel

private theorem box27758_4_gram60_run : box27758_4_gram59_left.bind (run row27758Orientation.signs 1 0x6194) = box27758_4_gram60_run0 :=
  box27758_4_gram60_run0_eq

private def box27758_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram60_run0 0 0 1 9 (185932737521832) false).map Grid.toRows)
private def box27758_4_gram60_left : Option (Grid 12) := box27758_4_gram60_leftRows.map Grid.ofRows
private theorem box27758_4_gram60_left_eq : splitChild? row27758Orientation.signs box27758_4_gram60_run0 0 0 1 9 (185932737521832) false = box27758_4_gram60_left := by decide +kernel

private def box27758_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram60_run0 0 0 1 9 (185932737521832) true).map Grid.toRows)
private def box27758_4_gram60_right : Option (Grid 12) := box27758_4_gram60_rightRows.map Grid.ofRows
private theorem box27758_4_gram60_right_eq : splitChild? row27758Orientation.signs box27758_4_gram60_run0 0 0 1 9 (185932737521832) true = box27758_4_gram60_right := by decide +kernel

private def box27758_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram60_left.bind (run row27758Orientation.signs 32 0x81b7b1a57164b593b193a18282718761a26182617621b9802180b398a165b984b184618465434381826153418490b48021608640823060946184b083b072438170814081874186418031819343919031))).map Grid.toRows)
private def box27758_4_gram61_run0 : Option (Grid 12) := box27758_4_gram61_run0Rows.map Grid.ofRows
private theorem box27758_4_gram61_run0_eq : (box27758_4_gram60_left.bind (run row27758Orientation.signs 32 0x81b7b1a57164b593b193a18282718761a26182617621b9802180b398a165b984b184618465434381826153418490b48021608640823060946184b083b072438170814081874186418031819343919031)) = box27758_4_gram61_run0 := by decide +kernel

private def box27758_4_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram61_run0.bind (run row27758Orientation.signs 8 0x81b7b1a57164b593b193a18282718761))).map Grid.toRows)
private def box27758_4_gram61_run32 : Option (Grid 12) := box27758_4_gram61_run32Rows.map Grid.ofRows
private theorem box27758_4_gram61_run32_eq : (box27758_4_gram61_run0.bind (run row27758Orientation.signs 8 0x81b7b1a57164b593b193a18282718761)) = box27758_4_gram61_run32 := by decide +kernel

private theorem box27758_4_gram61_run : box27758_4_gram60_left.bind (run row27758Orientation.signs 40 0x81b7b1a57164b593b193a18282718761a26182617621b9802180b398a165b984b184618465434381826153418490b48021608640823060946184b083b072438170814081874186418031819343919031) = box27758_4_gram61_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x81b7b1a57164b593b193a18282718761a26182617621b9802180b398a165b984b184618465434381826153418490b48021608640823060946184b083b072438170814081874186418031819343919031 box27758_4_gram61_run0_eq (box27758_4_gram61_run32_eq)

def box27758_4_gram61 : Tree 12 := .close 40 0x81b7b1a57164b593b193a18282718761a26182617621b9802180b398a165b984b184618465434381826153418490b48021608640823060946184b083b072438170814081874186418031819343919031
private theorem box27758_4_gram61_checked : box27758_4_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram61_run (by decide +kernel)

private def box27758_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram60_right.bind (run row27758Orientation.signs 32 0x615465a3a38282a1a281a861a361a26182613261a321218086403210a396a986a186a1656394609461846084659343814081a2618261a351a8415341803184902160864082304396a465a1656594619460946184608481938093439195419031))).map Grid.toRows)
private def box27758_4_gram62_run0 : Option (Grid 12) := box27758_4_gram62_run0Rows.map Grid.ofRows
private theorem box27758_4_gram62_run0_eq : (box27758_4_gram60_right.bind (run row27758Orientation.signs 32 0x615465a3a38282a1a281a861a361a26182613261a321218086403210a396a986a186a1656394609461846084659343814081a2618261a351a8415341803184902160864082304396a465a1656594619460946184608481938093439195419031)) = box27758_4_gram62_run0 := by decide +kernel

private def box27758_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram62_run0.bind (run row27758Orientation.signs 16 0x615465a3a38282a1a281a861a361a26182613261a321218086403210a396a986))).map Grid.toRows)
private def box27758_4_gram62_run32 : Option (Grid 12) := box27758_4_gram62_run32Rows.map Grid.ofRows
private theorem box27758_4_gram62_run32_eq : (box27758_4_gram62_run0.bind (run row27758Orientation.signs 16 0x615465a3a38282a1a281a861a361a26182613261a321218086403210a396a986)) = box27758_4_gram62_run32 := by decide +kernel

private theorem box27758_4_gram62_run : box27758_4_gram60_right.bind (run row27758Orientation.signs 48 0x615465a3a38282a1a281a861a361a26182613261a321218086403210a396a986a186a1656394609461846084659343814081a2618261a351a8415341803184902160864082304396a465a1656594619460946184608481938093439195419031) = box27758_4_gram62_run32 :=
  run_from_eq row27758Orientation.signs 32 16 0x615465a3a38282a1a281a861a361a26182613261a321218086403210a396a986a186a1656394609461846084659343814081a2618261a351a8415341803184902160864082304396a465a1656594619460946184608481938093439195419031 box27758_4_gram62_run0_eq (box27758_4_gram62_run32_eq)

def box27758_4_gram62 : Tree 12 := .close 48 0x615465a3a38282a1a281a861a361a26182613261a321218086403210a396a986a186a1656394609461846084659343814081a2618261a351a8415341803184902160864082304396a465a1656594619460946184608481938093439195419031
private theorem box27758_4_gram62_checked : box27758_4_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram62_run (by decide +kernel)

def box27758_4_gram60 : Tree 12 := .split 1 0x6194 1 9 (185932737521832) box27758_4_gram61 box27758_4_gram62
private theorem box27758_4_gram60_checked : box27758_4_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram60_run box27758_4_gram60_left_eq box27758_4_gram60_right_eq box27758_4_gram61_checked box27758_4_gram62_checked

private def box27758_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram59_right.bind (run row27758Orientation.signs 32 0x65a3a38282a1a281a861a361a2618261a32121803210a396a986a18686a5a16585936593a861a2618261a35165415341a82143968296a1656394618492646593925342814361a26182615261654153414260216086404396a165639461946094618460846543))).map Grid.toRows)
private def box27758_4_gram63_run0 : Option (Grid 12) := box27758_4_gram63_run0Rows.map Grid.ofRows
private theorem box27758_4_gram63_run0_eq : (box27758_4_gram59_right.bind (run row27758Orientation.signs 32 0x65a3a38282a1a281a861a361a2618261a32121803210a396a986a18686a5a16585936593a861a2618261a35165415341a82143968296a1656394618492646593925342814361a26182615261654153414260216086404396a165639461946094618460846543)) = box27758_4_gram63_run0 := by decide +kernel

private def box27758_4_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram63_run0.bind (run row27758Orientation.signs 19 0x65a3a38282a1a281a861a361a2618261a32121803210a396a986a18686a5a16585936593a861))).map Grid.toRows)
private def box27758_4_gram63_run32 : Option (Grid 12) := box27758_4_gram63_run32Rows.map Grid.ofRows
private theorem box27758_4_gram63_run32_eq : (box27758_4_gram63_run0.bind (run row27758Orientation.signs 19 0x65a3a38282a1a281a861a361a2618261a32121803210a396a986a18686a5a16585936593a861)) = box27758_4_gram63_run32 := by decide +kernel

private theorem box27758_4_gram63_run : box27758_4_gram59_right.bind (run row27758Orientation.signs 51 0x65a3a38282a1a281a861a361a2618261a32121803210a396a986a18686a5a16585936593a861a2618261a35165415341a82143968296a1656394618492646593925342814361a26182615261654153414260216086404396a165639461946094618460846543) = box27758_4_gram63_run32 :=
  run_from_eq row27758Orientation.signs 32 19 0x65a3a38282a1a281a861a361a2618261a32121803210a396a986a18686a5a16585936593a861a2618261a35165415341a82143968296a1656394618492646593925342814361a26182615261654153414260216086404396a165639461946094618460846543 box27758_4_gram63_run0_eq (box27758_4_gram63_run32_eq)

def box27758_4_gram63 : Tree 12 := .close 51 0x65a3a38282a1a281a861a361a2618261a32121803210a396a986a18686a5a16585936593a861a2618261a35165415341a82143968296a1656394618492646593925342814361a26182615261654153414260216086404396a165639461946094618460846543
private theorem box27758_4_gram63_checked : box27758_4_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram63_run (by decide +kernel)

def box27758_4_gram59 : Tree 12 := .split 11 0x43814081849040818031619481934391809195419031 4 6 (-91174383340238) box27758_4_gram60 box27758_4_gram63
private theorem box27758_4_gram59_checked : box27758_4_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram47_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram59_run box27758_4_gram59_left_eq box27758_4_gram59_right_eq box27758_4_gram60_checked box27758_4_gram63_checked

def box27758_4_gram47 : Tree 12 := .split 0 0x0 1 9 (166230412370487) box27758_4_gram48 box27758_4_gram59
private theorem box27758_4_gram47_checked : box27758_4_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram47_run box27758_4_gram47_left_eq box27758_4_gram47_right_eq box27758_4_gram48_checked box27758_4_gram59_checked

private def box27758_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram46_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_4_gram64_run0 : Option (Grid 12) := box27758_4_gram64_run0Rows.map Grid.ofRows
private theorem box27758_4_gram64_run0_eq : (box27758_4_gram46_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_4_gram64_run0 := by decide +kernel

private theorem box27758_4_gram64_run : box27758_4_gram46_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_4_gram64_run0 :=
  box27758_4_gram64_run0_eq

private def box27758_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram64_run0 0 0 1 9 (166230412370487) false).map Grid.toRows)
private def box27758_4_gram64_left : Option (Grid 12) := box27758_4_gram64_leftRows.map Grid.ofRows
private theorem box27758_4_gram64_left_eq : splitChild? row27758Orientation.signs box27758_4_gram64_run0 0 0 1 9 (166230412370487) false = box27758_4_gram64_left := by decide +kernel

private def box27758_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram64_run0 0 0 1 9 (166230412370487) true).map Grid.toRows)
private def box27758_4_gram64_right : Option (Grid 12) := box27758_4_gram64_rightRows.map Grid.ofRows
private theorem box27758_4_gram64_right_eq : splitChild? row27758Orientation.signs box27758_4_gram64_run0 0 0 1 9 (166230412370487) true = box27758_4_gram64_right := by decide +kernel

private def box27758_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram64_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_4_gram65_run0 : Option (Grid 12) := box27758_4_gram65_run0Rows.map Grid.ofRows
private theorem box27758_4_gram65_run0_eq : (box27758_4_gram64_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_4_gram65_run0 := by decide +kernel

private theorem box27758_4_gram65_run : box27758_4_gram64_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_4_gram65_run0 :=
  box27758_4_gram65_run0_eq

private def box27758_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram65_run0 0 0 4 6 (-45390111607062) false).map Grid.toRows)
private def box27758_4_gram65_left : Option (Grid 12) := box27758_4_gram65_leftRows.map Grid.ofRows
private theorem box27758_4_gram65_left_eq : splitChild? row27758Orientation.signs box27758_4_gram65_run0 0 0 4 6 (-45390111607062) false = box27758_4_gram65_left := by decide +kernel

private def box27758_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram65_run0 0 0 4 6 (-45390111607062) true).map Grid.toRows)
private def box27758_4_gram65_right : Option (Grid 12) := box27758_4_gram65_rightRows.map Grid.ofRows
private theorem box27758_4_gram65_right_eq : splitChild? row27758Orientation.signs box27758_4_gram65_run0 0 0 4 6 (-45390111607062) true = box27758_4_gram65_right := by decide +kernel

private def box27758_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram65_left.bind (run row27758Orientation.signs 4 0x5341403143966194))).map Grid.toRows)
private def box27758_4_gram66_run0 : Option (Grid 12) := box27758_4_gram66_run0Rows.map Grid.ofRows
private theorem box27758_4_gram66_run0_eq : (box27758_4_gram65_left.bind (run row27758Orientation.signs 4 0x5341403143966194)) = box27758_4_gram66_run0 := by decide +kernel

private theorem box27758_4_gram66_run : box27758_4_gram65_left.bind (run row27758Orientation.signs 4 0x5341403143966194) = box27758_4_gram66_run0 :=
  box27758_4_gram66_run0_eq

private def box27758_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram66_run0 0 0 1 9 (146528087219142) false).map Grid.toRows)
private def box27758_4_gram66_left : Option (Grid 12) := box27758_4_gram66_leftRows.map Grid.ofRows
private theorem box27758_4_gram66_left_eq : splitChild? row27758Orientation.signs box27758_4_gram66_run0 0 0 1 9 (146528087219142) false = box27758_4_gram66_left := by decide +kernel

private def box27758_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram66_run0 0 0 1 9 (146528087219142) true).map Grid.toRows)
private def box27758_4_gram66_right : Option (Grid 12) := box27758_4_gram66_rightRows.map Grid.ofRows
private theorem box27758_4_gram66_right_eq : splitChild? row27758Orientation.signs box27758_4_gram66_run0 0 0 1 9 (146528087219142) true = box27758_4_gram66_right := by decide +kernel

private def box27758_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram66_left.bind (run row27758Orientation.signs 32 0x85a686a5a861a84085a66543a062a871a461a06186404396a895a16563946094618460846593874185416541534180314031439686946394619461848493819380434391))).map Grid.toRows)
private def box27758_4_gram67_run0 : Option (Grid 12) := box27758_4_gram67_run0Rows.map Grid.ofRows
private theorem box27758_4_gram67_run0_eq : (box27758_4_gram66_left.bind (run row27758Orientation.signs 32 0x85a686a5a861a84085a66543a062a871a461a06186404396a895a16563946094618460846593874185416541534180314031439686946394619461848493819380434391)) = box27758_4_gram67_run0 := by decide +kernel

private def box27758_4_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram67_run0.bind (run row27758Orientation.signs 2 0x85a686a5))).map Grid.toRows)
private def box27758_4_gram67_run32 : Option (Grid 12) := box27758_4_gram67_run32Rows.map Grid.ofRows
private theorem box27758_4_gram67_run32_eq : (box27758_4_gram67_run0.bind (run row27758Orientation.signs 2 0x85a686a5)) = box27758_4_gram67_run32 := by decide +kernel

private theorem box27758_4_gram67_run : box27758_4_gram66_left.bind (run row27758Orientation.signs 34 0x85a686a5a861a84085a66543a062a871a461a06186404396a895a16563946094618460846593874185416541534180314031439686946394619461848493819380434391) = box27758_4_gram67_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0x85a686a5a861a84085a66543a062a871a461a06186404396a895a16563946094618460846593874185416541534180314031439686946394619461848493819380434391 box27758_4_gram67_run0_eq (box27758_4_gram67_run32_eq)

def box27758_4_gram67 : Tree 12 := .close 34 0x85a686a5a861a84085a66543a062a871a461a06186404396a895a16563946094618460846593874185416541534180314031439686946394619461848493819380434391
private theorem box27758_4_gram67_checked : box27758_4_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram67_run (by decide +kernel)

private def box27758_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram66_right.bind (run row27758Orientation.signs 17 0xa281a261826186412160a16561946094618460846593849381936543914380434391))).map Grid.toRows)
private def box27758_4_gram68_run0 : Option (Grid 12) := box27758_4_gram68_run0Rows.map Grid.ofRows
private theorem box27758_4_gram68_run0_eq : (box27758_4_gram66_right.bind (run row27758Orientation.signs 17 0xa281a261826186412160a16561946094618460846593849381936543914380434391)) = box27758_4_gram68_run0 := by decide +kernel

private theorem box27758_4_gram68_run : box27758_4_gram66_right.bind (run row27758Orientation.signs 17 0xa281a261826186412160a16561946094618460846593849381936543914380434391) = box27758_4_gram68_run0 :=
  box27758_4_gram68_run0_eq

def box27758_4_gram68 : Tree 12 := .close 17 0xa281a261826186412160a16561946094618460846593849381936543914380434391
private theorem box27758_4_gram68_checked : box27758_4_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram68_run (by decide +kernel)

def box27758_4_gram66 : Tree 12 := .split 4 0x5341403143966194 1 9 (146528087219142) box27758_4_gram67 box27758_4_gram68
private theorem box27758_4_gram66_checked : box27758_4_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram66_run box27758_4_gram66_left_eq box27758_4_gram66_right_eq box27758_4_gram67_checked box27758_4_gram68_checked

private def box27758_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram65_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_4_gram69_run0 : Option (Grid 12) := box27758_4_gram69_run0Rows.map Grid.ofRows
private theorem box27758_4_gram69_run0_eq : (box27758_4_gram65_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_4_gram69_run0 := by decide +kernel

private theorem box27758_4_gram69_run : box27758_4_gram65_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_4_gram69_run0 :=
  box27758_4_gram69_run0_eq

def box27758_4_gram69 : Tree 12 := .close 2 0x94314396
private theorem box27758_4_gram69_checked : box27758_4_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram69_run (by decide +kernel)

def box27758_4_gram65 : Tree 12 := .split 1 0x4391 4 6 (-45390111607062) box27758_4_gram66 box27758_4_gram69
private theorem box27758_4_gram65_checked : box27758_4_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram65_run box27758_4_gram65_left_eq box27758_4_gram65_right_eq box27758_4_gram66_checked box27758_4_gram69_checked

private def box27758_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_4_gram70_run0 : Option (Grid 12) := box27758_4_gram70_run0Rows.map Grid.ofRows
private theorem box27758_4_gram70_run0_eq : (box27758_4_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_4_gram70_run0 := by decide +kernel

private theorem box27758_4_gram70_run : box27758_4_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_4_gram70_run0 :=
  box27758_4_gram70_run0_eq

def box27758_4_gram70 : Tree 12 := .close 3 0x419391434391
private theorem box27758_4_gram70_checked : box27758_4_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram64_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram70_run (by decide +kernel)

def box27758_4_gram64 : Tree 12 := .split 1 0x4396 1 9 (166230412370487) box27758_4_gram65 box27758_4_gram70
private theorem box27758_4_gram64_checked : box27758_4_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram64_run box27758_4_gram64_left_eq box27758_4_gram64_right_eq box27758_4_gram65_checked box27758_4_gram70_checked

def box27758_4_gram46 : Tree 12 := .split 0 0x0 4 6 (-68282247473650) box27758_4_gram47 box27758_4_gram64
theorem box27758_4_gram46_checked : box27758_4_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram46_run box27758_4_gram46_left_eq box27758_4_gram46_right_eq box27758_4_gram47_checked box27758_4_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
