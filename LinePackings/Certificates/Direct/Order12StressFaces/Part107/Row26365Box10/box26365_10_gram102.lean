module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

/-! # Gram checks for row 26365 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_10_gram102_run : box26365_10_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram0_right

private def box26365_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram0_right 0 0 2 4 (-108180146741068) false).map Grid.toRows)
private def box26365_10_gram102_left : Option (Grid 12) := box26365_10_gram102_leftRows.map Grid.ofRows
private theorem box26365_10_gram102_left_eq : splitChild? row26365Orientation.signs box26365_10_gram0_right 0 0 2 4 (-108180146741068) false = box26365_10_gram102_left := by decide +kernel

private def box26365_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram0_right 0 0 2 4 (-108180146741068) true).map Grid.toRows)
private def box26365_10_gram102_right : Option (Grid 12) := box26365_10_gram102_rightRows.map Grid.ofRows
private theorem box26365_10_gram102_right_eq : splitChild? row26365Orientation.signs box26365_10_gram0_right 0 0 2 4 (-108180146741068) true = box26365_10_gram102_right := by decide +kernel

private def box26365_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram102_left.bind (run row26365Orientation.signs 13 0xa261a186a821a261924090418043904284329132423132402140))).map Grid.toRows)
private def box26365_10_gram103_run0 : Option (Grid 12) := box26365_10_gram103_run0Rows.map Grid.ofRows
private theorem box26365_10_gram103_run0_eq : (box26365_10_gram102_left.bind (run row26365Orientation.signs 13 0xa261a186a821a261924090418043904284329132423132402140)) = box26365_10_gram103_run0 := by decide +kernel

private theorem box26365_10_gram103_run : box26365_10_gram102_left.bind (run row26365Orientation.signs 13 0xa261a186a821a261924090418043904284329132423132402140) = box26365_10_gram103_run0 :=
  box26365_10_gram103_run0_eq

private def box26365_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram103_run0 0 0 2 9 (-75605361628822) false).map Grid.toRows)
private def box26365_10_gram103_left : Option (Grid 12) := box26365_10_gram103_leftRows.map Grid.ofRows
private theorem box26365_10_gram103_left_eq : splitChild? row26365Orientation.signs box26365_10_gram103_run0 0 0 2 9 (-75605361628822) false = box26365_10_gram103_left := by decide +kernel

private def box26365_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram103_run0 0 0 2 9 (-75605361628822) true).map Grid.toRows)
private def box26365_10_gram103_right : Option (Grid 12) := box26365_10_gram103_rightRows.map Grid.ofRows
private theorem box26365_10_gram103_right_eq : splitChild? row26365Orientation.signs box26365_10_gram103_run0 0 0 2 9 (-75605361628822) true = box26365_10_gram103_right := by decide +kernel

private theorem box26365_10_gram104_run : box26365_10_gram103_left.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram103_left :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram103_left

private def box26365_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram103_left 0 0 2 4 (-141082769845351) false).map Grid.toRows)
private def box26365_10_gram104_left : Option (Grid 12) := box26365_10_gram104_leftRows.map Grid.ofRows
private theorem box26365_10_gram104_left_eq : splitChild? row26365Orientation.signs box26365_10_gram103_left 0 0 2 4 (-141082769845351) false = box26365_10_gram104_left := by decide +kernel

private def box26365_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram103_left 0 0 2 4 (-141082769845351) true).map Grid.toRows)
private def box26365_10_gram104_right : Option (Grid 12) := box26365_10_gram104_rightRows.map Grid.ofRows
private theorem box26365_10_gram104_right_eq : splitChild? row26365Orientation.signs box26365_10_gram103_left 0 0 2 4 (-141082769845351) true = box26365_10_gram104_right := by decide +kernel

private def box26365_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram104_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_10_gram105_run0 : Option (Grid 12) := box26365_10_gram105_run0Rows.map Grid.ofRows
private theorem box26365_10_gram105_run0_eq : (box26365_10_gram104_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_10_gram105_run0 := by decide +kernel

private theorem box26365_10_gram105_run : box26365_10_gram104_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_10_gram105_run0 :=
  box26365_10_gram105_run0_eq

def box26365_10_gram105 : Tree 12 := .close 1 0x4120
private theorem box26365_10_gram105_checked : box26365_10_gram105.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram104_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram105_run (by decide +kernel)

private def box26365_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram104_right.bind (run row26365Orientation.signs 11 0xa261a186a821a1656543964091406394609296429042))).map Grid.toRows)
private def box26365_10_gram106_run0 : Option (Grid 12) := box26365_10_gram106_run0Rows.map Grid.ofRows
private theorem box26365_10_gram106_run0_eq : (box26365_10_gram104_right.bind (run row26365Orientation.signs 11 0xa261a186a821a1656543964091406394609296429042)) = box26365_10_gram106_run0 := by decide +kernel

private theorem box26365_10_gram106_run : box26365_10_gram104_right.bind (run row26365Orientation.signs 11 0xa261a186a821a1656543964091406394609296429042) = box26365_10_gram106_run0 :=
  box26365_10_gram106_run0_eq

private def box26365_10_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram106_run0 0 0 2 9 (-95867030059167) false).map Grid.toRows)
private def box26365_10_gram106_left : Option (Grid 12) := box26365_10_gram106_leftRows.map Grid.ofRows
private theorem box26365_10_gram106_left_eq : splitChild? row26365Orientation.signs box26365_10_gram106_run0 0 0 2 9 (-95867030059167) false = box26365_10_gram106_left := by decide +kernel

private def box26365_10_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram106_run0 0 0 2 9 (-95867030059167) true).map Grid.toRows)
private def box26365_10_gram106_right : Option (Grid 12) := box26365_10_gram106_rightRows.map Grid.ofRows
private theorem box26365_10_gram106_right_eq : splitChild? row26365Orientation.signs box26365_10_gram106_run0 0 0 2 9 (-95867030059167) true = box26365_10_gram106_right := by decide +kernel

private def box26365_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram106_left.bind (run row26365Orientation.signs 17 0xa186a1657094529365439072a8213290964063407094907270967692749260929642))).map Grid.toRows)
private def box26365_10_gram107_run0 : Option (Grid 12) := box26365_10_gram107_run0Rows.map Grid.ofRows
private theorem box26365_10_gram107_run0_eq : (box26365_10_gram106_left.bind (run row26365Orientation.signs 17 0xa186a1657094529365439072a8213290964063407094907270967692749260929642)) = box26365_10_gram107_run0 := by decide +kernel

private theorem box26365_10_gram107_run : box26365_10_gram106_left.bind (run row26365Orientation.signs 17 0xa186a1657094529365439072a8213290964063407094907270967692749260929642) = box26365_10_gram107_run0 :=
  box26365_10_gram107_run0_eq

private def box26365_10_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram107_run0 0 0 2 4 (-124631458293210) false).map Grid.toRows)
private def box26365_10_gram107_left : Option (Grid 12) := box26365_10_gram107_leftRows.map Grid.ofRows
private theorem box26365_10_gram107_left_eq : splitChild? row26365Orientation.signs box26365_10_gram107_run0 0 0 2 4 (-124631458293210) false = box26365_10_gram107_left := by decide +kernel

private def box26365_10_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram107_run0 0 0 2 4 (-124631458293210) true).map Grid.toRows)
private def box26365_10_gram107_right : Option (Grid 12) := box26365_10_gram107_rightRows.map Grid.ofRows
private theorem box26365_10_gram107_right_eq : splitChild? row26365Orientation.signs box26365_10_gram107_run0 0 0 2 4 (-124631458293210) true = box26365_10_gram107_right := by decide +kernel

private def box26365_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram107_left.bind (run row26365Orientation.signs 28 0x82a1a281a261823181a6a186a1953294a953a962a951a251a821a32193409140a386a186639432942194529396429042a251a82132402140))).map Grid.toRows)
private def box26365_10_gram108_run0 : Option (Grid 12) := box26365_10_gram108_run0Rows.map Grid.ofRows
private theorem box26365_10_gram108_run0_eq : (box26365_10_gram107_left.bind (run row26365Orientation.signs 28 0x82a1a281a261823181a6a186a1953294a953a962a951a251a821a32193409140a386a186639432942194529396429042a251a82132402140)) = box26365_10_gram108_run0 := by decide +kernel

private theorem box26365_10_gram108_run : box26365_10_gram107_left.bind (run row26365Orientation.signs 28 0x82a1a281a261823181a6a186a1953294a953a962a951a251a821a32193409140a386a186639432942194529396429042a251a82132402140) = box26365_10_gram108_run0 :=
  box26365_10_gram108_run0_eq

def box26365_10_gram108 : Tree 12 := .close 28 0x82a1a281a261823181a6a186a1953294a953a962a951a251a821a32193409140a386a186639432942194529396429042a251a82132402140
private theorem box26365_10_gram108_checked : box26365_10_gram108.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram107_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram108_run (by decide +kernel)

private def box26365_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram107_right.bind (run row26365Orientation.signs 29 0x86a1a861a821a186a195a9538143a962a8428432a2513240a386a1863264a8428460634091406140529390726042321021947092609296429042))).map Grid.toRows)
private def box26365_10_gram109_run0 : Option (Grid 12) := box26365_10_gram109_run0Rows.map Grid.ofRows
private theorem box26365_10_gram109_run0_eq : (box26365_10_gram107_right.bind (run row26365Orientation.signs 29 0x86a1a861a821a186a195a9538143a962a8428432a2513240a386a1863264a8428460634091406140529390726042321021947092609296429042)) = box26365_10_gram109_run0 := by decide +kernel

private theorem box26365_10_gram109_run : box26365_10_gram107_right.bind (run row26365Orientation.signs 29 0x86a1a861a821a186a195a9538143a962a8428432a2513240a386a1863264a8428460634091406140529390726042321021947092609296429042) = box26365_10_gram109_run0 :=
  box26365_10_gram109_run0_eq

def box26365_10_gram109 : Tree 12 := .close 29 0x86a1a861a821a186a195a9538143a962a8428432a2513240a386a1863264a8428460634091406140529390726042321021947092609296429042
private theorem box26365_10_gram109_checked : box26365_10_gram109.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram107_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram109_run (by decide +kernel)

def box26365_10_gram107 : Tree 12 := .split 17 0xa186a1657094529365439072a8213290964063407094907270967692749260929642 2 4 (-124631458293210) box26365_10_gram108 box26365_10_gram109
private theorem box26365_10_gram107_checked : box26365_10_gram107.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram106_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram107_run box26365_10_gram107_left_eq box26365_10_gram107_right_eq box26365_10_gram108_checked box26365_10_gram109_checked

private def box26365_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram106_right.bind (run row26365Orientation.signs 32 0xa041a031a386a186a195a843a962a261a061a251a341a32163406140a186a1956092a962a951a251a821a186a1656593a253a251a821964063406140a386a186a165659352936092a251a82132909640634091406140a18621945293609296429042a8213290))).map Grid.toRows)
private def box26365_10_gram110_run0 : Option (Grid 12) := box26365_10_gram110_run0Rows.map Grid.ofRows
private theorem box26365_10_gram110_run0_eq : (box26365_10_gram106_right.bind (run row26365Orientation.signs 32 0xa041a031a386a186a195a843a962a261a061a251a341a32163406140a186a1956092a962a951a251a821a186a1656593a253a251a821964063406140a386a186a165659352936092a251a82132909640634091406140a18621945293609296429042a8213290)) = box26365_10_gram110_run0 := by decide +kernel

private def box26365_10_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram110_run0.bind (run row26365Orientation.signs 19 0xa041a031a386a186a195a843a962a261a061a251a341a32163406140a186a1956092a962a951))).map Grid.toRows)
private def box26365_10_gram110_run32 : Option (Grid 12) := box26365_10_gram110_run32Rows.map Grid.ofRows
private theorem box26365_10_gram110_run32_eq : (box26365_10_gram110_run0.bind (run row26365Orientation.signs 19 0xa041a031a386a186a195a843a962a261a061a251a341a32163406140a186a1956092a962a951)) = box26365_10_gram110_run32 := by decide +kernel

private theorem box26365_10_gram110_run : box26365_10_gram106_right.bind (run row26365Orientation.signs 51 0xa041a031a386a186a195a843a962a261a061a251a341a32163406140a186a1956092a962a951a251a821a186a1656593a253a251a821964063406140a386a186a165659352936092a251a82132909640634091406140a18621945293609296429042a8213290) = box26365_10_gram110_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xa041a031a386a186a195a843a962a261a061a251a341a32163406140a186a1956092a962a951a251a821a186a1656593a253a251a821964063406140a386a186a165659352936092a251a82132909640634091406140a18621945293609296429042a8213290 box26365_10_gram110_run0_eq (box26365_10_gram110_run32_eq)

def box26365_10_gram110 : Tree 12 := .close 51 0xa041a031a386a186a195a843a962a261a061a251a341a32163406140a186a1956092a962a951a251a821a186a1656593a253a251a821964063406140a386a186a165659352936092a251a82132909640634091406140a18621945293609296429042a8213290
private theorem box26365_10_gram110_checked : box26365_10_gram110.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram106_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram110_run (by decide +kernel)

def box26365_10_gram106 : Tree 12 := .split 11 0xa261a186a821a1656543964091406394609296429042 2 9 (-95867030059167) box26365_10_gram107 box26365_10_gram110
private theorem box26365_10_gram106_checked : box26365_10_gram106.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram104_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram106_run box26365_10_gram106_left_eq box26365_10_gram106_right_eq box26365_10_gram107_checked box26365_10_gram110_checked

def box26365_10_gram104 : Tree 12 := .split 0 0x0 2 4 (-141082769845351) box26365_10_gram105 box26365_10_gram106
private theorem box26365_10_gram104_checked : box26365_10_gram104.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram103_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram104_run box26365_10_gram104_left_eq box26365_10_gram104_right_eq box26365_10_gram105_checked box26365_10_gram106_checked

private def box26365_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram103_right.bind (run row26365Orientation.signs 32 0x803181a6a195a95381438043a8b2a962a32196402196a386a186a1656593a2938463a9536092a3629042a951a821429096409340634061402196a3866092a251a8219640634091406140a186a1656593529360929042a251429096409340634061406310a18632945293609296429042a82142903290))).map Grid.toRows)
private def box26365_10_gram111_run0 : Option (Grid 12) := box26365_10_gram111_run0Rows.map Grid.ofRows
private theorem box26365_10_gram111_run0_eq : (box26365_10_gram103_right.bind (run row26365Orientation.signs 32 0x803181a6a195a95381438043a8b2a962a32196402196a386a186a1656593a2938463a9536092a3629042a951a821429096409340634061402196a3866092a251a8219640634091406140a186a1656593529360929042a251429096409340634061406310a18632945293609296429042a82142903290)) = box26365_10_gram111_run0 := by decide +kernel

private def box26365_10_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram111_run0.bind (run row26365Orientation.signs 27 0x803181a6a195a95381438043a8b2a962a32196402196a386a186a1656593a2938463a9536092a3629042a951a8214290964093406340))).map Grid.toRows)
private def box26365_10_gram111_run32 : Option (Grid 12) := box26365_10_gram111_run32Rows.map Grid.ofRows
private theorem box26365_10_gram111_run32_eq : (box26365_10_gram111_run0.bind (run row26365Orientation.signs 27 0x803181a6a195a95381438043a8b2a962a32196402196a386a186a1656593a2938463a9536092a3629042a951a8214290964093406340)) = box26365_10_gram111_run32 := by decide +kernel

private theorem box26365_10_gram111_run : box26365_10_gram103_right.bind (run row26365Orientation.signs 59 0x803181a6a195a95381438043a8b2a962a32196402196a386a186a1656593a2938463a9536092a3629042a951a821429096409340634061402196a3866092a251a8219640634091406140a186a1656593529360929042a251429096409340634061406310a18632945293609296429042a82142903290) = box26365_10_gram111_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0x803181a6a195a95381438043a8b2a962a32196402196a386a186a1656593a2938463a9536092a3629042a951a821429096409340634061402196a3866092a251a8219640634091406140a186a1656593529360929042a251429096409340634061406310a18632945293609296429042a82142903290 box26365_10_gram111_run0_eq (box26365_10_gram111_run32_eq)

def box26365_10_gram111 : Tree 12 := .close 59 0x803181a6a195a95381438043a8b2a962a32196402196a386a186a1656593a2938463a9536092a3629042a951a821429096409340634061402196a3866092a251a8219640634091406140a186a1656593529360929042a251429096409340634061406310a18632945293609296429042a82142903290
private theorem box26365_10_gram111_checked : box26365_10_gram111.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram103_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram111_run (by decide +kernel)

def box26365_10_gram103 : Tree 12 := .split 13 0xa261a186a821a261924090418043904284329132423132402140 2 9 (-75605361628822) box26365_10_gram104 box26365_10_gram111
private theorem box26365_10_gram103_checked : box26365_10_gram103.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram102_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram103_run box26365_10_gram103_left_eq box26365_10_gram103_right_eq box26365_10_gram104_checked box26365_10_gram111_checked

private def box26365_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram102_right.bind (run row26365Orientation.signs 2 0x32808462))).map Grid.toRows)
private def box26365_10_gram112_run0 : Option (Grid 12) := box26365_10_gram112_run0Rows.map Grid.ofRows
private theorem box26365_10_gram112_run0_eq : (box26365_10_gram102_right.bind (run row26365Orientation.signs 2 0x32808462)) = box26365_10_gram112_run0 := by decide +kernel

private theorem box26365_10_gram112_run : box26365_10_gram102_right.bind (run row26365Orientation.signs 2 0x32808462) = box26365_10_gram112_run0 :=
  box26365_10_gram112_run0_eq

private def box26365_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram112_run0 0 0 2 9 (-70267208676881) false).map Grid.toRows)
private def box26365_10_gram112_left : Option (Grid 12) := box26365_10_gram112_leftRows.map Grid.ofRows
private theorem box26365_10_gram112_left_eq : splitChild? row26365Orientation.signs box26365_10_gram112_run0 0 0 2 9 (-70267208676881) false = box26365_10_gram112_left := by decide +kernel

private def box26365_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram112_run0 0 0 2 9 (-70267208676881) true).map Grid.toRows)
private def box26365_10_gram112_right : Option (Grid 12) := box26365_10_gram112_rightRows.map Grid.ofRows
private theorem box26365_10_gram112_right_eq : splitChild? row26365Orientation.signs box26365_10_gram112_run0 0 0 2 9 (-70267208676881) true = box26365_10_gram112_right := by decide +kernel

private theorem box26365_10_gram113_run : box26365_10_gram112_left.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram112_left :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram112_left

private def box26365_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram112_left 0 0 2 4 (-68389163570705) false).map Grid.toRows)
private def box26365_10_gram113_left : Option (Grid 12) := box26365_10_gram113_leftRows.map Grid.ofRows
private theorem box26365_10_gram113_left_eq : splitChild? row26365Orientation.signs box26365_10_gram112_left 0 0 2 4 (-68389163570705) false = box26365_10_gram113_left := by decide +kernel

private def box26365_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram112_left 0 0 2 4 (-68389163570705) true).map Grid.toRows)
private def box26365_10_gram113_right : Option (Grid 12) := box26365_10_gram113_rightRows.map Grid.ofRows
private theorem box26365_10_gram113_right_eq : splitChild? row26365Orientation.signs box26365_10_gram112_left 0 0 2 4 (-68389163570705) true = box26365_10_gram113_right := by decide +kernel

private theorem box26365_10_gram114_run : box26365_10_gram113_left.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram113_left :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram113_left

private def box26365_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram113_left 0 0 2 9 (-93197953583197) false).map Grid.toRows)
private def box26365_10_gram114_left : Option (Grid 12) := box26365_10_gram114_leftRows.map Grid.ofRows
private theorem box26365_10_gram114_left_eq : splitChild? row26365Orientation.signs box26365_10_gram113_left 0 0 2 9 (-93197953583197) false = box26365_10_gram114_left := by decide +kernel

private def box26365_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram113_left 0 0 2 9 (-93197953583197) true).map Grid.toRows)
private def box26365_10_gram114_right : Option (Grid 12) := box26365_10_gram114_rightRows.map Grid.ofRows
private theorem box26365_10_gram114_right_eq : splitChild? row26365Orientation.signs box26365_10_gram113_left 0 0 2 9 (-93197953583197) true = box26365_10_gram114_right := by decide +kernel

private def box26365_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram114_left.bind (run row26365Orientation.signs 32 0xa953a962a35252a1a251532196409340924021303210a297a386a18652a35293a95360929072a842a342904284328132a251a3215321429096409340634032406140214021303210a386a186a165a394219465935293709260929072a842843232902160964093406340914061409130709660929072964063107096706476927492609296429042))).map Grid.toRows)
private def box26365_10_gram115_run0 : Option (Grid 12) := box26365_10_gram115_run0Rows.map Grid.ofRows
private theorem box26365_10_gram115_run0_eq : (box26365_10_gram114_left.bind (run row26365Orientation.signs 32 0xa953a962a35252a1a251532196409340924021303210a297a386a18652a35293a95360929072a842a342904284328132a251a3215321429096409340634032406140214021303210a386a186a165a394219465935293709260929072a842843232902160964093406340914061409130709660929072964063107096706476927492609296429042)) = box26365_10_gram115_run0 := by decide +kernel

private def box26365_10_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram115_run0.bind (run row26365Orientation.signs 32 0xa953a962a35252a1a251532196409340924021303210a297a386a18652a35293a95360929072a842a342904284328132a251a3215321429096409340634032406140214021303210))).map Grid.toRows)
private def box26365_10_gram115_run32 : Option (Grid 12) := box26365_10_gram115_run32Rows.map Grid.ofRows
private theorem box26365_10_gram115_run32_eq : (box26365_10_gram115_run0.bind (run row26365Orientation.signs 32 0xa953a962a35252a1a251532196409340924021303210a297a386a18652a35293a95360929072a842a342904284328132a251a3215321429096409340634032406140214021303210)) = box26365_10_gram115_run32 := by decide +kernel

private def box26365_10_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram115_run32.bind (run row26365Orientation.signs 4 0xa953a962a35252a1))).map Grid.toRows)
private def box26365_10_gram115_run64 : Option (Grid 12) := box26365_10_gram115_run64Rows.map Grid.ofRows
private theorem box26365_10_gram115_run64_eq : (box26365_10_gram115_run32.bind (run row26365Orientation.signs 4 0xa953a962a35252a1)) = box26365_10_gram115_run64 := by decide +kernel

private theorem box26365_10_gram115_run : box26365_10_gram114_left.bind (run row26365Orientation.signs 68 0xa953a962a35252a1a251532196409340924021303210a297a386a18652a35293a95360929072a842a342904284328132a251a3215321429096409340634032406140214021303210a386a186a165a394219465935293709260929072a842843232902160964093406340914061409130709660929072964063107096706476927492609296429042) = box26365_10_gram115_run64 :=
  run_from_eq row26365Orientation.signs 32 36 0xa953a962a35252a1a251532196409340924021303210a297a386a18652a35293a95360929072a842a342904284328132a251a3215321429096409340634032406140214021303210a386a186a165a394219465935293709260929072a842843232902160964093406340914061409130709660929072964063107096706476927492609296429042 box26365_10_gram115_run0_eq (run_from_eq row26365Orientation.signs 32 4 0xa953a962a35252a1a251532196409340924021303210a297a386a18652a35293a95360929072a842a342904284328132a251a3215321429096409340634032406140214021303210 box26365_10_gram115_run32_eq (box26365_10_gram115_run64_eq))

def box26365_10_gram115 : Tree 12 := .close 68 0xa953a962a35252a1a251532196409340924021303210a297a386a18652a35293a95360929072a842a342904284328132a251a3215321429096409340634032406140214021303210a386a186a165a394219465935293709260929072a842843232902160964093406340914061409130709660929072964063107096706476927492609296429042
private theorem box26365_10_gram115_checked : box26365_10_gram115.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram114_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram115_run (by decide +kernel)

private def box26365_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram114_right.bind (run row26365Orientation.signs 29 0x20a7a293a953a321532121402130a386a186529381432143a8428432634032403210219460929072913232909640709663947692609296429042))).map Grid.toRows)
private def box26365_10_gram116_run0 : Option (Grid 12) := box26365_10_gram116_run0Rows.map Grid.ofRows
private theorem box26365_10_gram116_run0_eq : (box26365_10_gram114_right.bind (run row26365Orientation.signs 29 0x20a7a293a953a321532121402130a386a186529381432143a8428432634032403210219460929072913232909640709663947692609296429042)) = box26365_10_gram116_run0 := by decide +kernel

private theorem box26365_10_gram116_run : box26365_10_gram114_right.bind (run row26365Orientation.signs 29 0x20a7a293a953a321532121402130a386a186529381432143a8428432634032403210219460929072913232909640709663947692609296429042) = box26365_10_gram116_run0 :=
  box26365_10_gram116_run0_eq

def box26365_10_gram116 : Tree 12 := .close 29 0x20a7a293a953a321532121402130a386a186529381432143a8428432634032403210219460929072913232909640709663947692609296429042
private theorem box26365_10_gram116_checked : box26365_10_gram116.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram114_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram116_run (by decide +kernel)

def box26365_10_gram114 : Tree 12 := .split 0 0x0 2 9 (-93197953583197) box26365_10_gram115 box26365_10_gram116
private theorem box26365_10_gram114_checked : box26365_10_gram114.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram113_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram114_run box26365_10_gram114_left_eq box26365_10_gram114_right_eq box26365_10_gram115_checked box26365_10_gram116_checked

private def box26365_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram113_right.bind (run row26365Orientation.signs 5 0x82408420804384628042))).map Grid.toRows)
private def box26365_10_gram117_run0 : Option (Grid 12) := box26365_10_gram117_run0Rows.map Grid.ofRows
private theorem box26365_10_gram117_run0_eq : (box26365_10_gram113_right.bind (run row26365Orientation.signs 5 0x82408420804384628042)) = box26365_10_gram117_run0 := by decide +kernel

private theorem box26365_10_gram117_run : box26365_10_gram113_right.bind (run row26365Orientation.signs 5 0x82408420804384628042) = box26365_10_gram117_run0 :=
  box26365_10_gram117_run0_eq

def box26365_10_gram117 : Tree 12 := .close 5 0x82408420804384628042
private theorem box26365_10_gram117_checked : box26365_10_gram117.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram113_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram117_run (by decide +kernel)

def box26365_10_gram113 : Tree 12 := .split 0 0x0 2 4 (-68389163570705) box26365_10_gram114 box26365_10_gram117
private theorem box26365_10_gram113_checked : box26365_10_gram113.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram112_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram113_run box26365_10_gram113_left_eq box26365_10_gram113_right_eq box26365_10_gram114_checked box26365_10_gram117_checked

private def box26365_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram112_right.bind (run row26365Orientation.signs 32 0x803180212130321081a6a19561438043a972634291328132a2514231634021303210a186a1655293814363929642843265a1a951602184603240214021304210a18621948043a8428432324021304210219491323240213042102194324021304210219432402130421032102194a26491324231324021304210321021949132213032102194913232909062))).map Grid.toRows)
private def box26365_10_gram118_run0 : Option (Grid 12) := box26365_10_gram118_run0Rows.map Grid.ofRows
private theorem box26365_10_gram118_run0_eq : (box26365_10_gram112_right.bind (run row26365Orientation.signs 32 0x803180212130321081a6a19561438043a972634291328132a2514231634021303210a186a1655293814363929642843265a1a951602184603240214021304210a18621948043a8428432324021304210219491323240213042102194324021304210219432402130421032102194a26491324231324021304210321021949132213032102194913232909062)) = box26365_10_gram118_run0 := by decide +kernel

private def box26365_10_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram118_run0.bind (run row26365Orientation.signs 32 0x803180212130321081a6a19561438043a972634291328132a2514231634021303210a186a1655293814363929642843265a1a951602184603240214021304210a18621948043a84284323240))).map Grid.toRows)
private def box26365_10_gram118_run32 : Option (Grid 12) := box26365_10_gram118_run32Rows.map Grid.ofRows
private theorem box26365_10_gram118_run32_eq : (box26365_10_gram118_run0.bind (run row26365Orientation.signs 32 0x803180212130321081a6a19561438043a972634291328132a2514231634021303210a186a1655293814363929642843265a1a951602184603240214021304210a18621948043a84284323240)) = box26365_10_gram118_run32 := by decide +kernel

private def box26365_10_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram118_run32.bind (run row26365Orientation.signs 6 0x803180212130321081a6a195))).map Grid.toRows)
private def box26365_10_gram118_run64 : Option (Grid 12) := box26365_10_gram118_run64Rows.map Grid.ofRows
private theorem box26365_10_gram118_run64_eq : (box26365_10_gram118_run32.bind (run row26365Orientation.signs 6 0x803180212130321081a6a195)) = box26365_10_gram118_run64 := by decide +kernel

private theorem box26365_10_gram118_run : box26365_10_gram112_right.bind (run row26365Orientation.signs 70 0x803180212130321081a6a19561438043a972634291328132a2514231634021303210a186a1655293814363929642843265a1a951602184603240214021304210a18621948043a8428432324021304210219491323240213042102194324021304210219432402130421032102194a26491324231324021304210321021949132213032102194913232909062) = box26365_10_gram118_run64 :=
  run_from_eq row26365Orientation.signs 32 38 0x803180212130321081a6a19561438043a972634291328132a2514231634021303210a186a1655293814363929642843265a1a951602184603240214021304210a18621948043a8428432324021304210219491323240213042102194324021304210219432402130421032102194a26491324231324021304210321021949132213032102194913232909062 box26365_10_gram118_run0_eq (run_from_eq row26365Orientation.signs 32 6 0x803180212130321081a6a19561438043a972634291328132a2514231634021303210a186a1655293814363929642843265a1a951602184603240214021304210a18621948043a84284323240 box26365_10_gram118_run32_eq (box26365_10_gram118_run64_eq))

def box26365_10_gram118 : Tree 12 := .close 70 0x803180212130321081a6a19561438043a972634291328132a2514231634021303210a186a1655293814363929642843265a1a951602184603240214021304210a18621948043a8428432324021304210219491323240213042102194324021304210219432402130421032102194a26491324231324021304210321021949132213032102194913232909062
private theorem box26365_10_gram118_checked : box26365_10_gram118.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram112_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram118_run (by decide +kernel)

def box26365_10_gram112 : Tree 12 := .split 2 0x32808462 2 9 (-70267208676881) box26365_10_gram113 box26365_10_gram118
private theorem box26365_10_gram112_checked : box26365_10_gram112.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram102_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram112_run box26365_10_gram112_left_eq box26365_10_gram112_right_eq box26365_10_gram113_checked box26365_10_gram118_checked

def box26365_10_gram102 : Tree 12 := .split 0 0x0 2 4 (-108180146741068) box26365_10_gram103 box26365_10_gram112
theorem box26365_10_gram102_checked : box26365_10_gram102.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram102_run box26365_10_gram102_left_eq box26365_10_gram102_right_eq box26365_10_gram103_checked box26365_10_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
