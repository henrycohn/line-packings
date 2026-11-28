module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram85_right.bind (run row27688Orientation.signs 24 0xa387538773857583857353877385958398738573738598a3758385739571a38753877385917497a37583954175a3a387))).map Grid.toRows)
private def box27688_14_gram117_run0 : Option (Grid 12) := box27688_14_gram117_run0Rows.map Grid.ofRows
private theorem box27688_14_gram117_run0_eq : (box27688_14_gram85_right.bind (run row27688Orientation.signs 24 0xa387538773857583857353877385958398738573738598a3758385739571a38753877385917497a37583954175a3a387)) = box27688_14_gram117_run0 := by decide +kernel

private theorem box27688_14_gram117_run : box27688_14_gram85_right.bind (run row27688Orientation.signs 24 0xa387538773857583857353877385958398738573738598a3758385739571a38753877385917497a37583954175a3a387) = box27688_14_gram117_run0 :=
  box27688_14_gram117_run0_eq

private def box27688_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram117_run0 0 0 1 7 (-50403822783732) false).map Grid.toRows)
private def box27688_14_gram117_left : Option (Grid 12) := box27688_14_gram117_leftRows.map Grid.ofRows
private theorem box27688_14_gram117_left_eq : splitChild? row27688Orientation.signs box27688_14_gram117_run0 0 0 1 7 (-50403822783732) false = box27688_14_gram117_left := by decide +kernel

private def box27688_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram117_run0 0 0 1 7 (-50403822783732) true).map Grid.toRows)
private def box27688_14_gram117_right : Option (Grid 12) := box27688_14_gram117_rightRows.map Grid.ofRows
private theorem box27688_14_gram117_right_eq : splitChild? row27688Orientation.signs box27688_14_gram117_run0 0 0 1 7 (-50403822783732) true = box27688_14_gram117_right := by decide +kernel

private def box27688_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram117_left.bind (run row27688Orientation.signs 4 0x7051503150737031))).map Grid.toRows)
private def box27688_14_gram118_run0 : Option (Grid 12) := box27688_14_gram118_run0Rows.map Grid.ofRows
private theorem box27688_14_gram118_run0_eq : (box27688_14_gram117_left.bind (run row27688Orientation.signs 4 0x7051503150737031)) = box27688_14_gram118_run0 := by decide +kernel

private theorem box27688_14_gram118_run : box27688_14_gram117_left.bind (run row27688Orientation.signs 4 0x7051503150737031) = box27688_14_gram118_run0 :=
  box27688_14_gram118_run0_eq

private def box27688_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram118_run0 0 0 3 7 (79969215971778) false).map Grid.toRows)
private def box27688_14_gram118_left : Option (Grid 12) := box27688_14_gram118_leftRows.map Grid.ofRows
private theorem box27688_14_gram118_left_eq : splitChild? row27688Orientation.signs box27688_14_gram118_run0 0 0 3 7 (79969215971778) false = box27688_14_gram118_left := by decide +kernel

private def box27688_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram118_run0 0 0 3 7 (79969215971778) true).map Grid.toRows)
private def box27688_14_gram118_right : Option (Grid 12) := box27688_14_gram118_rightRows.map Grid.ofRows
private theorem box27688_14_gram118_right_eq : splitChild? row27688Orientation.signs box27688_14_gram118_run0 0 0 3 7 (79969215971778) true = box27688_14_gram118_right := by decide +kernel

private def box27688_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram118_left.bind (run row27688Orientation.signs 32 0xb576763263b932b73275b26596a375a36352538752b6a6b5b265b5a375a3b273527363b9538752b6b3a5b5a375a3a973b573857363723270b3a7a387538785737031))).map Grid.toRows)
private def box27688_14_gram119_run0 : Option (Grid 12) := box27688_14_gram119_run0Rows.map Grid.ofRows
private theorem box27688_14_gram119_run0_eq : (box27688_14_gram118_left.bind (run row27688Orientation.signs 32 0xb576763263b932b73275b26596a375a36352538752b6a6b5b265b5a375a3b273527363b9538752b6b3a5b5a375a3a973b573857363723270b3a7a387538785737031)) = box27688_14_gram119_run0 := by decide +kernel

private def box27688_14_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram119_run0.bind (run row27688Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27688_14_gram119_run32 : Option (Grid 12) := box27688_14_gram119_run32Rows.map Grid.ofRows
private theorem box27688_14_gram119_run32_eq : (box27688_14_gram119_run0.bind (run row27688Orientation.signs 1 0xb576)) = box27688_14_gram119_run32 := by decide +kernel

private theorem box27688_14_gram119_run : box27688_14_gram118_left.bind (run row27688Orientation.signs 33 0xb576763263b932b73275b26596a375a36352538752b6a6b5b265b5a375a3b273527363b9538752b6b3a5b5a375a3a973b573857363723270b3a7a387538785737031) = box27688_14_gram119_run32 :=
  run_from_eq row27688Orientation.signs 32 1 0xb576763263b932b73275b26596a375a36352538752b6a6b5b265b5a375a3b273527363b9538752b6b3a5b5a375a3a973b573857363723270b3a7a387538785737031 box27688_14_gram119_run0_eq (box27688_14_gram119_run32_eq)

def box27688_14_gram119 : Tree 12 := .close 33 0xb576763263b932b73275b26596a375a36352538752b6a6b5b265b5a375a3b273527363b9538752b6b3a5b5a375a3a973b573857363723270b3a7a387538785737031
private theorem box27688_14_gram119_checked : box27688_14_gram119.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram118_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram119_run (by decide +kernel)

private def box27688_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram118_right.bind (run row27688Orientation.signs 13 0x52b6b265b5a3b573b27352733270b3a7a3877385b37575838573))).map Grid.toRows)
private def box27688_14_gram120_run0 : Option (Grid 12) := box27688_14_gram120_run0Rows.map Grid.ofRows
private theorem box27688_14_gram120_run0_eq : (box27688_14_gram118_right.bind (run row27688Orientation.signs 13 0x52b6b265b5a3b573b27352733270b3a7a3877385b37575838573)) = box27688_14_gram120_run0 := by decide +kernel

private theorem box27688_14_gram120_run : box27688_14_gram118_right.bind (run row27688Orientation.signs 13 0x52b6b265b5a3b573b27352733270b3a7a3877385b37575838573) = box27688_14_gram120_run0 :=
  box27688_14_gram120_run0_eq

def box27688_14_gram120 : Tree 12 := .close 13 0x52b6b265b5a3b573b27352733270b3a7a3877385b37575838573
private theorem box27688_14_gram120_checked : box27688_14_gram120.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram120_run (by decide +kernel)

def box27688_14_gram118 : Tree 12 := .split 4 0x7051503150737031 3 7 (79969215971778) box27688_14_gram119 box27688_14_gram120
private theorem box27688_14_gram118_checked : box27688_14_gram118.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram117_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram118_run box27688_14_gram118_left_eq box27688_14_gram118_right_eq box27688_14_gram119_checked box27688_14_gram120_checked

private def box27688_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram117_right.bind (run row27688Orientation.signs 32 0x9175759471949174975497a395a354a3a493758391839873a9534381957154715371735143519731753153a984a743a7a38791a5a395738571858175917497a395a3a493a1938193a953758195718571a4715371974153a9a38791a57385917498a397a395a3a19381937583918385739173a9539853957153719731a387538773858175917498a397a395a37583a973857354715371))).map Grid.toRows)
private def box27688_14_gram121_run0 : Option (Grid 12) := box27688_14_gram121_run0Rows.map Grid.ofRows
private theorem box27688_14_gram121_run0_eq : (box27688_14_gram117_right.bind (run row27688Orientation.signs 32 0x9175759471949174975497a395a354a3a493758391839873a9534381957154715371735143519731753153a984a743a7a38791a5a395738571858175917497a395a3a493a1938193a953758195718571a4715371974153a9a38791a57385917498a397a395a3a19381937583918385739173a9539853957153719731a387538773858175917498a397a395a37583a973857354715371)) = box27688_14_gram121_run0 := by decide +kernel

private def box27688_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram121_run0.bind (run row27688Orientation.signs 32 0x9175759471949174975497a395a354a3a493758391839873a9534381957154715371735143519731753153a984a743a7a38791a5a395738571858175917497a395a3a493a1938193a953758195718571a47153719741))).map Grid.toRows)
private def box27688_14_gram121_run32 : Option (Grid 12) := box27688_14_gram121_run32Rows.map Grid.ofRows
private theorem box27688_14_gram121_run32_eq : (box27688_14_gram121_run0.bind (run row27688Orientation.signs 32 0x9175759471949174975497a395a354a3a493758391839873a9534381957154715371735143519731753153a984a743a7a38791a5a395738571858175917497a395a3a493a1938193a953758195718571a47153719741)) = box27688_14_gram121_run32 := by decide +kernel

private def box27688_14_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram121_run32.bind (run row27688Orientation.signs 11 0x9175759471949174975497a395a354a3a49375839183))).map Grid.toRows)
private def box27688_14_gram121_run64 : Option (Grid 12) := box27688_14_gram121_run64Rows.map Grid.ofRows
private theorem box27688_14_gram121_run64_eq : (box27688_14_gram121_run32.bind (run row27688Orientation.signs 11 0x9175759471949174975497a395a354a3a49375839183)) = box27688_14_gram121_run64 := by decide +kernel

private theorem box27688_14_gram121_run : box27688_14_gram117_right.bind (run row27688Orientation.signs 75 0x9175759471949174975497a395a354a3a493758391839873a9534381957154715371735143519731753153a984a743a7a38791a5a395738571858175917497a395a3a493a1938193a953758195718571a4715371974153a9a38791a57385917498a397a395a3a19381937583918385739173a9539853957153719731a387538773858175917498a397a395a37583a973857354715371) = box27688_14_gram121_run64 :=
  run_from_eq row27688Orientation.signs 32 43 0x9175759471949174975497a395a354a3a493758391839873a9534381957154715371735143519731753153a984a743a7a38791a5a395738571858175917497a395a3a493a1938193a953758195718571a4715371974153a9a38791a57385917498a397a395a3a19381937583918385739173a9539853957153719731a387538773858175917498a397a395a37583a973857354715371 box27688_14_gram121_run0_eq (run_from_eq row27688Orientation.signs 32 11 0x9175759471949174975497a395a354a3a493758391839873a9534381957154715371735143519731753153a984a743a7a38791a5a395738571858175917497a395a3a493a1938193a953758195718571a47153719741 box27688_14_gram121_run32_eq (box27688_14_gram121_run64_eq))

def box27688_14_gram121 : Tree 12 := .close 75 0x9175759471949174975497a395a354a3a493758391839873a9534381957154715371735143519731753153a984a743a7a38791a5a395738571858175917497a395a3a493a1938193a953758195718571a4715371974153a9a38791a57385917498a397a395a3a19381937583918385739173a9539853957153719731a387538773858175917498a397a395a37583a973857354715371
private theorem box27688_14_gram121_checked : box27688_14_gram121.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram117_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram121_run (by decide +kernel)

def box27688_14_gram117 : Tree 12 := .split 24 0xa387538773857583857353877385958398738573738598a3758385739571a38753877385917497a37583954175a3a387 1 7 (-50403822783732) box27688_14_gram118 box27688_14_gram121
theorem box27688_14_gram117_checked : box27688_14_gram117.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram117_run box27688_14_gram117_left_eq box27688_14_gram117_right_eq box27688_14_gram118_checked box27688_14_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
