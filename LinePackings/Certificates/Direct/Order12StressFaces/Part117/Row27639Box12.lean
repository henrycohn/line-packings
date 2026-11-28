module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27639_12_start : Option (Grid 12) := box27639_12_startRows.map Grid.ofRows
private theorem box27639_12_start_eq : (some (angleStart row27639Pattern row27639Cuts (208221114021707, 208590549928640))) = box27639_12_start := by decide +kernel

private def box27639_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_start.bind (run row27639Orientation.signs 3 0xa39586b19140))).map Grid.toRows)
private def box27639_12_gram0_run0 : Option (Grid 12) := box27639_12_gram0_run0Rows.map Grid.ofRows
private theorem box27639_12_gram0_run0_eq : (box27639_12_start.bind (run row27639Orientation.signs 3 0xa39586b19140)) = box27639_12_gram0_run0 := by decide +kernel

private theorem box27639_12_gram0_run : box27639_12_start.bind (run row27639Orientation.signs 3 0xa39586b19140) = box27639_12_gram0_run0 :=
  box27639_12_gram0_run0_eq

private def box27639_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram0_run0 0 0 1 9 (126761267470040) false).map Grid.toRows)
private def box27639_12_gram0_left : Option (Grid 12) := box27639_12_gram0_leftRows.map Grid.ofRows
private theorem box27639_12_gram0_left_eq : splitChild? row27639Orientation.signs box27639_12_gram0_run0 0 0 1 9 (126761267470040) false = box27639_12_gram0_left := by decide +kernel

private def box27639_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram0_run0 0 0 1 9 (126761267470040) true).map Grid.toRows)
private def box27639_12_gram0_right : Option (Grid 12) := box27639_12_gram0_rightRows.map Grid.ofRows
private theorem box27639_12_gram0_right_eq : splitChild? row27639Orientation.signs box27639_12_gram0_run0 0 0 1 9 (126761267470040) true = box27639_12_gram0_right := by decide +kernel

private def box27639_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram0_left.bind (run row27639Orientation.signs 1 0x9681))).map Grid.toRows)
private def box27639_12_gram1_run0 : Option (Grid 12) := box27639_12_gram1_run0Rows.map Grid.ofRows
private theorem box27639_12_gram1_run0_eq : (box27639_12_gram0_left.bind (run row27639Orientation.signs 1 0x9681)) = box27639_12_gram1_run0 := by decide +kernel

private theorem box27639_12_gram1_run : box27639_12_gram0_left.bind (run row27639Orientation.signs 1 0x9681) = box27639_12_gram1_run0 :=
  box27639_12_gram1_run0_eq

private def box27639_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram1_run0 0 0 1 9 (88301742794613) false).map Grid.toRows)
private def box27639_12_gram1_left : Option (Grid 12) := box27639_12_gram1_leftRows.map Grid.ofRows
private theorem box27639_12_gram1_left_eq : splitChild? row27639Orientation.signs box27639_12_gram1_run0 0 0 1 9 (88301742794613) false = box27639_12_gram1_left := by decide +kernel

private def box27639_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram1_run0 0 0 1 9 (88301742794613) true).map Grid.toRows)
private def box27639_12_gram1_right : Option (Grid 12) := box27639_12_gram1_rightRows.map Grid.ofRows
private theorem box27639_12_gram1_right_eq : splitChild? row27639Orientation.signs box27639_12_gram1_run0 0 0 1 9 (88301742794613) true = box27639_12_gram1_right := by decide +kernel

private def box27639_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861))).map Grid.toRows)
private def box27639_12_gram2_run0 : Option (Grid 12) := box27639_12_gram2_run0Rows.map Grid.ofRows
private theorem box27639_12_gram2_run0_eq : (box27639_12_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861)) = box27639_12_gram2_run0 := by decide +kernel

private theorem box27639_12_gram2_run : box27639_12_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861) = box27639_12_gram2_run0 :=
  box27639_12_gram2_run0_eq

def box27639_12_gram2 : Tree 12 := .close 10 0x943143b9b486b386639484938691439196819861
private theorem box27639_12_gram2_checked : box27639_12_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_12_gram2_run (by decide +kernel)

private def box27639_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram1_right.bind (run row27639Orientation.signs 10 0x6194819396819861216061949681819398619031))).map Grid.toRows)
private def box27639_12_gram3_run0 : Option (Grid 12) := box27639_12_gram3_run0Rows.map Grid.ofRows
private theorem box27639_12_gram3_run0_eq : (box27639_12_gram1_right.bind (run row27639Orientation.signs 10 0x6194819396819861216061949681819398619031)) = box27639_12_gram3_run0 := by decide +kernel

private theorem box27639_12_gram3_run : box27639_12_gram1_right.bind (run row27639Orientation.signs 10 0x6194819396819861216061949681819398619031) = box27639_12_gram3_run0 :=
  box27639_12_gram3_run0_eq

private def box27639_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram3_run0 0 0 1 11 (56484366866207) false).map Grid.toRows)
private def box27639_12_gram3_left : Option (Grid 12) := box27639_12_gram3_leftRows.map Grid.ofRows
private theorem box27639_12_gram3_left_eq : splitChild? row27639Orientation.signs box27639_12_gram3_run0 0 0 1 11 (56484366866207) false = box27639_12_gram3_left := by decide +kernel

private def box27639_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram3_run0 0 0 1 11 (56484366866207) true).map Grid.toRows)
private def box27639_12_gram3_right : Option (Grid 12) := box27639_12_gram3_rightRows.map Grid.ofRows
private theorem box27639_12_gram3_right_eq : splitChild? row27639Orientation.signs box27639_12_gram3_run0 0 0 1 11 (56484366866207) true = box27639_12_gram3_right := by decide +kernel

private def box27639_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1))).map Grid.toRows)
private def box27639_12_gram4_run0 : Option (Grid 12) := box27639_12_gram4_run0Rows.map Grid.ofRows
private theorem box27639_12_gram4_run0_eq : (box27639_12_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1)) = box27639_12_gram4_run0 := by decide +kernel

private theorem box27639_12_gram4_run : box27639_12_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1) = box27639_12_gram4_run0 :=
  box27639_12_gram4_run0_eq

def box27639_12_gram4 : Tree 12 := .close 3 0x918698b196b1
private theorem box27639_12_gram4_checked : box27639_12_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_12_gram4_run (by decide +kernel)

private def box27639_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram3_right.bind (run row27639Orientation.signs 32 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9b3866194326163212130321063b996b8b39898b6b386b18691866194326163212130321096b8639898b69186619481933261219092b6918661948193b261923190312190321096b8639898b692b6b18691866394619481934391b2619031219096b898b692b6b286b1869186619481938261219096b898b692b6b28686b1b261))).map Grid.toRows)
private def box27639_12_gram5_run0 : Option (Grid 12) := box27639_12_gram5_run0Rows.map Grid.ofRows
private theorem box27639_12_gram5_run0_eq : (box27639_12_gram3_right.bind (run row27639Orientation.signs 32 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9b3866194326163212130321063b996b8b39898b6b386b18691866194326163212130321096b8639898b69186619481933261219092b6918661948193b261923190312190321096b8639898b692b6b18691866394619481934391b2619031219096b898b692b6b286b1869186619481938261219096b898b692b6b28686b1b261)) = box27639_12_gram5_run0 := by decide +kernel

private def box27639_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram5_run0.bind (run row27639Orientation.signs 32 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9b3866194326163212130321063b996b8b39898b6b386b18691866194326163212130321096b8639898b69186619481933261219092b6918661948193b2619231))).map Grid.toRows)
private def box27639_12_gram5_run32 : Option (Grid 12) := box27639_12_gram5_run32Rows.map Grid.ofRows
private theorem box27639_12_gram5_run32_eq : (box27639_12_gram5_run0.bind (run row27639Orientation.signs 32 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9b3866194326163212130321063b996b8b39898b6b386b18691866194326163212130321096b8639898b69186619481933261219092b6918661948193b2619231)) = box27639_12_gram5_run32 := by decide +kernel

private def box27639_12_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram5_run32.bind (run row27639Orientation.signs 20 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9))).map Grid.toRows)
private def box27639_12_gram5_run64 : Option (Grid 12) := box27639_12_gram5_run64Rows.map Grid.ofRows
private theorem box27639_12_gram5_run64_eq : (box27639_12_gram5_run32.bind (run row27639Orientation.signs 20 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9)) = box27639_12_gram5_run64 := by decide +kernel

private theorem box27639_12_gram5_run : box27639_12_gram3_right.bind (run row27639Orientation.signs 84 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9b3866194326163212130321063b996b8b39898b6b386b18691866194326163212130321096b8639898b69186619481933261219092b6918661948193b261923190312190321096b8639898b692b6b18691866394619481934391b2619031219096b898b692b6b286b1869186619481938261219096b898b692b6b28686b1b261) = box27639_12_gram5_run64 :=
  run_from_eq row27639Orientation.signs 32 52 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9b3866194326163212130321063b996b8b39898b6b386b18691866194326163212130321096b8639898b69186619481933261219092b6918661948193b261923190312190321096b8639898b692b6b18691866394619481934391b2619031219096b898b692b6b286b1869186619481938261219096b898b692b6b28686b1b261 box27639_12_gram5_run0_eq (run_from_eq row27639Orientation.signs 32 20 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9b3866194326163212130321063b996b8b39898b6b386b18691866194326163212130321096b8639898b69186619481933261219092b6918661948193b2619231 box27639_12_gram5_run32_eq (box27639_12_gram5_run64_eq))

def box27639_12_gram5 : Tree 12 := .close 84 0x206360323261603160212130321063b9b38661949683b392b26192613261923163212130321063b9b3866194326163212130321063b996b8b39898b6b386b18691866194326163212130321096b8639898b69186619481933261219092b6918661948193b261923190312190321096b8639898b692b6b18691866394619481934391b2619031219096b898b692b6b286b1869186619481938261219096b898b692b6b28686b1b261
private theorem box27639_12_gram5_checked : box27639_12_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_12_gram5_run (by decide +kernel)

def box27639_12_gram3 : Tree 12 := .split 10 0x6194819396819861216061949681819398619031 1 11 (56484366866207) box27639_12_gram4 box27639_12_gram5
private theorem box27639_12_gram3_checked : box27639_12_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_12_gram3_run box27639_12_gram3_left_eq box27639_12_gram3_right_eq box27639_12_gram4_checked box27639_12_gram5_checked

def box27639_12_gram1 : Tree 12 := .split 1 0x9681 1 9 (88301742794613) box27639_12_gram2 box27639_12_gram3
private theorem box27639_12_gram1_checked : box27639_12_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_12_gram1_run box27639_12_gram1_left_eq box27639_12_gram1_right_eq box27639_12_gram2_checked box27639_12_gram3_checked

private def box27639_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_12_gram6_run0 : Option (Grid 12) := box27639_12_gram6_run0Rows.map Grid.ofRows
private theorem box27639_12_gram6_run0_eq : (box27639_12_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_12_gram6_run0 := by decide +kernel

private theorem box27639_12_gram6_run : box27639_12_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_12_gram6_run0 :=
  box27639_12_gram6_run0_eq

private def box27639_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram6_run0 0 0 1 9 (165220792145467) false).map Grid.toRows)
private def box27639_12_gram6_left : Option (Grid 12) := box27639_12_gram6_leftRows.map Grid.ofRows
private theorem box27639_12_gram6_left_eq : splitChild? row27639Orientation.signs box27639_12_gram6_run0 0 0 1 9 (165220792145467) false = box27639_12_gram6_left := by decide +kernel

private def box27639_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram6_run0 0 0 1 9 (165220792145467) true).map Grid.toRows)
private def box27639_12_gram6_right : Option (Grid 12) := box27639_12_gram6_rightRows.map Grid.ofRows
private theorem box27639_12_gram6_right_eq : splitChild? row27639Orientation.signs box27639_12_gram6_run0 0 0 1 9 (165220792145467) true = box27639_12_gram6_right := by decide +kernel

private def box27639_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram6_left.bind (run row27639Orientation.signs 7 0x6021216061946094968198619031))).map Grid.toRows)
private def box27639_12_gram7_run0 : Option (Grid 12) := box27639_12_gram7_run0Rows.map Grid.ofRows
private theorem box27639_12_gram7_run0_eq : (box27639_12_gram6_left.bind (run row27639Orientation.signs 7 0x6021216061946094968198619031)) = box27639_12_gram7_run0 := by decide +kernel

private theorem box27639_12_gram7_run : box27639_12_gram6_left.bind (run row27639Orientation.signs 7 0x6021216061946094968198619031) = box27639_12_gram7_run0 :=
  box27639_12_gram7_run0_eq

private def box27639_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram7_run0 0 0 1 11 (56006213320177) false).map Grid.toRows)
private def box27639_12_gram7_left : Option (Grid 12) := box27639_12_gram7_leftRows.map Grid.ofRows
private theorem box27639_12_gram7_left_eq : splitChild? row27639Orientation.signs box27639_12_gram7_run0 0 0 1 11 (56006213320177) false = box27639_12_gram7_left := by decide +kernel

private def box27639_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram7_run0 0 0 1 11 (56006213320177) true).map Grid.toRows)
private def box27639_12_gram7_right : Option (Grid 12) := box27639_12_gram7_rightRows.map Grid.ofRows
private theorem box27639_12_gram7_right_eq : splitChild? row27639Orientation.signs box27639_12_gram7_run0 0 0 1 11 (56006213320177) true = box27639_12_gram7_right := by decide +kernel

private def box27639_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210))).map Grid.toRows)
private def box27639_12_gram8_run0 : Option (Grid 12) := box27639_12_gram8_run0Rows.map Grid.ofRows
private theorem box27639_12_gram8_run0_eq : (box27639_12_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210)) = box27639_12_gram8_run0 := by decide +kernel

private theorem box27639_12_gram8_run : box27639_12_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210) = box27639_12_gram8_run0 :=
  box27639_12_gram8_run0_eq

private def box27639_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram8_run0 0 0 1 9 (145991029807753) false).map Grid.toRows)
private def box27639_12_gram8_left : Option (Grid 12) := box27639_12_gram8_leftRows.map Grid.ofRows
private theorem box27639_12_gram8_left_eq : splitChild? row27639Orientation.signs box27639_12_gram8_run0 0 0 1 9 (145991029807753) false = box27639_12_gram8_left := by decide +kernel

private def box27639_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram8_run0 0 0 1 9 (145991029807753) true).map Grid.toRows)
private def box27639_12_gram8_right : Option (Grid 12) := box27639_12_gram8_rightRows.map Grid.ofRows
private theorem box27639_12_gram8_right_eq : splitChild? row27639Orientation.signs box27639_12_gram8_run0 0 0 1 9 (145991029807753) true = box27639_12_gram8_right := by decide +kernel

private def box27639_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram8_left.bind (run row27639Orientation.signs 25 0x3061634163216021213061203261603121603210639163816021216061206094819398614031619481934391968198619031))).map Grid.toRows)
private def box27639_12_gram9_run0 : Option (Grid 12) := box27639_12_gram9_run0Rows.map Grid.ofRows
private theorem box27639_12_gram9_run0_eq : (box27639_12_gram8_left.bind (run row27639Orientation.signs 25 0x3061634163216021213061203261603121603210639163816021216061206094819398614031619481934391968198619031)) = box27639_12_gram9_run0 := by decide +kernel

private theorem box27639_12_gram9_run : box27639_12_gram8_left.bind (run row27639Orientation.signs 25 0x3061634163216021213061203261603121603210639163816021216061206094819398614031619481934391968198619031) = box27639_12_gram9_run0 :=
  box27639_12_gram9_run0_eq

def box27639_12_gram9 : Tree 12 := .close 25 0x3061634163216021213061203261603121603210639163816021216061206094819398614031619481934391968198619031
private theorem box27639_12_gram9_checked : box27639_12_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27639_12_gram9_run (by decide +kernel)

private def box27639_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram8_right.bind (run row27639Orientation.signs 32 0x92609230321090b6b0963261b06196319231603163216021213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a341403160212160a195639461946094849381934391409198619031))).map Grid.toRows)
private def box27639_12_gram10_run0 : Option (Grid 12) := box27639_12_gram10_run0Rows.map Grid.ofRows
private theorem box27639_12_gram10_run0_eq : (box27639_12_gram8_right.bind (run row27639Orientation.signs 32 0x92609230321090b6b0963261b06196319231603163216021213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a341403160212160a195639461946094849381934391409198619031)) = box27639_12_gram10_run0 := by decide +kernel

private def box27639_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram10_run0.bind (run row27639Orientation.signs 19 0x92609230321090b6b0963261b06196319231603163216021213032103261219032a9a28792b6))).map Grid.toRows)
private def box27639_12_gram10_run32 : Option (Grid 12) := box27639_12_gram10_run32Rows.map Grid.ofRows
private theorem box27639_12_gram10_run32_eq : (box27639_12_gram10_run0.bind (run row27639Orientation.signs 19 0x92609230321090b6b0963261b06196319231603163216021213032103261219032a9a28792b6)) = box27639_12_gram10_run32 := by decide +kernel

private theorem box27639_12_gram10_run : box27639_12_gram8_right.bind (run row27639Orientation.signs 51 0x92609230321090b6b0963261b06196319231603163216021213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a341403160212160a195639461946094849381934391409198619031) = box27639_12_gram10_run32 :=
  run_from_eq row27639Orientation.signs 32 19 0x92609230321090b6b0963261b06196319231603163216021213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a341403160212160a195639461946094849381934391409198619031 box27639_12_gram10_run0_eq (box27639_12_gram10_run32_eq)

def box27639_12_gram10 : Tree 12 := .close 51 0x92609230321090b6b0963261b06196319231603163216021213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a341403160212160a195639461946094849381934391409198619031
private theorem box27639_12_gram10_checked : box27639_12_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27639_12_gram10_run (by decide +kernel)

def box27639_12_gram8 : Tree 12 := .split 3 0x602121603210 1 9 (145991029807753) box27639_12_gram9 box27639_12_gram10
private theorem box27639_12_gram8_checked : box27639_12_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_12_gram8_run box27639_12_gram8_left_eq box27639_12_gram8_right_eq box27639_12_gram9_checked box27639_12_gram10_checked

private def box27639_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram7_right.bind (run row27639Orientation.signs 26 0x92b6b261219092b6b261219092b6b261219092b696b898b6b261a051216096b898b665b15061602196b8b186619498b196b186b1))).map Grid.toRows)
private def box27639_12_gram11_run0 : Option (Grid 12) := box27639_12_gram11_run0Rows.map Grid.ofRows
private theorem box27639_12_gram11_run0_eq : (box27639_12_gram7_right.bind (run row27639Orientation.signs 26 0x92b6b261219092b6b261219092b6b261219092b696b898b6b261a051216096b898b665b15061602196b8b186619498b196b186b1)) = box27639_12_gram11_run0 := by decide +kernel

private theorem box27639_12_gram11_run : box27639_12_gram7_right.bind (run row27639Orientation.signs 26 0x92b6b261219092b6b261219092b6b261219092b696b898b6b261a051216096b898b665b15061602196b8b186619498b196b186b1) = box27639_12_gram11_run0 :=
  box27639_12_gram11_run0_eq

private def box27639_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram11_run0 0 0 1 9 (145991029807753) false).map Grid.toRows)
private def box27639_12_gram11_left : Option (Grid 12) := box27639_12_gram11_leftRows.map Grid.ofRows
private theorem box27639_12_gram11_left_eq : splitChild? row27639Orientation.signs box27639_12_gram11_run0 0 0 1 9 (145991029807753) false = box27639_12_gram11_left := by decide +kernel

private def box27639_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram11_run0 0 0 1 9 (145991029807753) true).map Grid.toRows)
private def box27639_12_gram11_right : Option (Grid 12) := box27639_12_gram11_rightRows.map Grid.ofRows
private theorem box27639_12_gram11_right_eq : splitChild? row27639Orientation.signs box27639_12_gram11_run0 0 0 1 9 (145991029807753) true = box27639_12_gram11_right := by decide +kernel

private def box27639_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram11_left.bind (run row27639Orientation.signs 32 0xb261b25121306120321052a9a28792b6609452b1b261826152613261a84192314031a2902190321092b6b18663946194849381934391a091b2619231903121903210))).map Grid.toRows)
private def box27639_12_gram12_run0 : Option (Grid 12) := box27639_12_gram12_run0Rows.map Grid.ofRows
private theorem box27639_12_gram12_run0_eq : (box27639_12_gram11_left.bind (run row27639Orientation.signs 32 0xb261b25121306120321052a9a28792b6609452b1b261826152613261a84192314031a2902190321092b6b18663946194849381934391a091b2619231903121903210)) = box27639_12_gram12_run0 := by decide +kernel

private def box27639_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram12_run0.bind (run row27639Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27639_12_gram12_run32 : Option (Grid 12) := box27639_12_gram12_run32Rows.map Grid.ofRows
private theorem box27639_12_gram12_run32_eq : (box27639_12_gram12_run0.bind (run row27639Orientation.signs 1 0xb261)) = box27639_12_gram12_run32 := by decide +kernel

private theorem box27639_12_gram12_run : box27639_12_gram11_left.bind (run row27639Orientation.signs 33 0xb261b25121306120321052a9a28792b6609452b1b261826152613261a84192314031a2902190321092b6b18663946194849381934391a091b2619231903121903210) = box27639_12_gram12_run32 :=
  run_from_eq row27639Orientation.signs 32 1 0xb261b25121306120321052a9a28792b6609452b1b261826152613261a84192314031a2902190321092b6b18663946194849381934391a091b2619231903121903210 box27639_12_gram12_run0_eq (box27639_12_gram12_run32_eq)

def box27639_12_gram12 : Tree 12 := .close 33 0xb261b25121306120321052a9a28792b6609452b1b261826152613261a84192314031a2902190321092b6b18663946194849381934391a091b2619231903121903210
private theorem box27639_12_gram12_checked : box27639_12_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27639_12_gram12_run (by decide +kernel)

private def box27639_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram11_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_12_gram13_run0 : Option (Grid 12) := box27639_12_gram13_run0Rows.map Grid.ofRows
private theorem box27639_12_gram13_run0_eq : (box27639_12_gram11_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_12_gram13_run0 := by decide +kernel

private theorem box27639_12_gram13_run : box27639_12_gram11_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_12_gram13_run0 :=
  box27639_12_gram13_run0_eq

def box27639_12_gram13 : Tree 12 := .close 1 0xb091
private theorem box27639_12_gram13_checked : box27639_12_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27639_12_gram13_run (by decide +kernel)

def box27639_12_gram11 : Tree 12 := .split 26 0x92b6b261219092b6b261219092b6b261219092b696b898b6b261a051216096b898b665b15061602196b8b186619498b196b186b1 1 9 (145991029807753) box27639_12_gram12 box27639_12_gram13
private theorem box27639_12_gram11_checked : box27639_12_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_12_gram11_run box27639_12_gram11_left_eq box27639_12_gram11_right_eq box27639_12_gram12_checked box27639_12_gram13_checked

def box27639_12_gram7 : Tree 12 := .split 7 0x6021216061946094968198619031 1 11 (56006213320177) box27639_12_gram8 box27639_12_gram11
private theorem box27639_12_gram7_checked : box27639_12_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_12_gram7_run box27639_12_gram7_left_eq box27639_12_gram7_right_eq box27639_12_gram8_checked box27639_12_gram11_checked

private def box27639_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram6_right.bind (run row27639Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27639_12_gram14_run0 : Option (Grid 12) := box27639_12_gram14_run0Rows.map Grid.ofRows
private theorem box27639_12_gram14_run0_eq : (box27639_12_gram6_right.bind (run row27639Orientation.signs 1 0x96b1)) = box27639_12_gram14_run0 := by decide +kernel

private theorem box27639_12_gram14_run : box27639_12_gram6_right.bind (run row27639Orientation.signs 1 0x96b1) = box27639_12_gram14_run0 :=
  box27639_12_gram14_run0_eq

private def box27639_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram14_run0 0 0 1 9 (183409816297126) false).map Grid.toRows)
private def box27639_12_gram14_left : Option (Grid 12) := box27639_12_gram14_leftRows.map Grid.ofRows
private theorem box27639_12_gram14_left_eq : splitChild? row27639Orientation.signs box27639_12_gram14_run0 0 0 1 9 (183409816297126) false = box27639_12_gram14_left := by decide +kernel

private def box27639_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram14_run0 0 0 1 9 (183409816297126) true).map Grid.toRows)
private def box27639_12_gram14_right : Option (Grid 12) := box27639_12_gram14_rightRows.map Grid.ofRows
private theorem box27639_12_gram14_right_eq : splitChild? row27639Orientation.signs box27639_12_gram14_run0 0 0 1 9 (183409816297126) true = box27639_12_gram14_right := by decide +kernel

private def box27639_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram14_left.bind (run row27639Orientation.signs 13 0x2160612092b66094403143515210639454914391b09150919031))).map Grid.toRows)
private def box27639_12_gram15_run0 : Option (Grid 12) := box27639_12_gram15_run0Rows.map Grid.ofRows
private theorem box27639_12_gram15_run0_eq : (box27639_12_gram14_left.bind (run row27639Orientation.signs 13 0x2160612092b66094403143515210639454914391b09150919031)) = box27639_12_gram15_run0 := by decide +kernel

private theorem box27639_12_gram15_run : box27639_12_gram14_left.bind (run row27639Orientation.signs 13 0x2160612092b66094403143515210639454914391b09150919031) = box27639_12_gram15_run0 :=
  box27639_12_gram15_run0_eq

private def box27639_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram15_run0 0 0 1 11 (40623004509285) false).map Grid.toRows)
private def box27639_12_gram15_left : Option (Grid 12) := box27639_12_gram15_leftRows.map Grid.ofRows
private theorem box27639_12_gram15_left_eq : splitChild? row27639Orientation.signs box27639_12_gram15_run0 0 0 1 11 (40623004509285) false = box27639_12_gram15_left := by decide +kernel

private def box27639_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_12_gram15_run0 0 0 1 11 (40623004509285) true).map Grid.toRows)
private def box27639_12_gram15_right : Option (Grid 12) := box27639_12_gram15_rightRows.map Grid.ofRows
private theorem box27639_12_gram15_right_eq : splitChild? row27639Orientation.signs box27639_12_gram15_run0 0 0 1 11 (40623004509285) true = box27639_12_gram15_right := by decide +kernel

private def box27639_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram15_left.bind (run row27639Orientation.signs 18 0x92312130321092b6b26132616321213063203295529052a992b695b1b2619231b2103210))).map Grid.toRows)
private def box27639_12_gram16_run0 : Option (Grid 12) := box27639_12_gram16_run0Rows.map Grid.ofRows
private theorem box27639_12_gram16_run0_eq : (box27639_12_gram15_left.bind (run row27639Orientation.signs 18 0x92312130321092b6b26132616321213063203295529052a992b695b1b2619231b2103210)) = box27639_12_gram16_run0 := by decide +kernel

private theorem box27639_12_gram16_run : box27639_12_gram15_left.bind (run row27639Orientation.signs 18 0x92312130321092b6b26132616321213063203295529052a992b695b1b2619231b2103210) = box27639_12_gram16_run0 :=
  box27639_12_gram16_run0_eq

def box27639_12_gram16 : Tree 12 := .close 18 0x92312130321092b6b26132616321213063203295529052a992b695b1b2619231b2103210
private theorem box27639_12_gram16_checked : box27639_12_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27639_12_gram16_run (by decide +kernel)

private def box27639_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram15_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_12_gram17_run0 : Option (Grid 12) := box27639_12_gram17_run0Rows.map Grid.ofRows
private theorem box27639_12_gram17_run0_eq : (box27639_12_gram15_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_12_gram17_run0 := by decide +kernel

private theorem box27639_12_gram17_run : box27639_12_gram15_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_12_gram17_run0 :=
  box27639_12_gram17_run0_eq

def box27639_12_gram17 : Tree 12 := .close 1 0xb091
private theorem box27639_12_gram17_checked : box27639_12_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_12_gram17_run (by decide +kernel)

def box27639_12_gram15 : Tree 12 := .split 13 0x2160612092b66094403143515210639454914391b09150919031 1 11 (40623004509285) box27639_12_gram16 box27639_12_gram17
private theorem box27639_12_gram15_checked : box27639_12_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27639_12_gram15_run box27639_12_gram15_left_eq box27639_12_gram15_right_eq box27639_12_gram16_checked box27639_12_gram17_checked

private def box27639_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_12_gram14_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_12_gram18_run0 : Option (Grid 12) := box27639_12_gram18_run0Rows.map Grid.ofRows
private theorem box27639_12_gram18_run0_eq : (box27639_12_gram14_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_12_gram18_run0 := by decide +kernel

private theorem box27639_12_gram18_run : box27639_12_gram14_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_12_gram18_run0 :=
  box27639_12_gram18_run0_eq

def box27639_12_gram18 : Tree 12 := .close 1 0x9051
private theorem box27639_12_gram18_checked : box27639_12_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27639_12_gram18_run (by decide +kernel)

def box27639_12_gram14 : Tree 12 := .split 1 0x96b1 1 9 (183409816297126) box27639_12_gram15 box27639_12_gram18
private theorem box27639_12_gram14_checked : box27639_12_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_12_gram14_run box27639_12_gram14_left_eq box27639_12_gram14_right_eq box27639_12_gram15_checked box27639_12_gram18_checked

def box27639_12_gram6 : Tree 12 := .split 1 0xa195 1 9 (165220792145467) box27639_12_gram7 box27639_12_gram14
private theorem box27639_12_gram6_checked : box27639_12_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_12_gram6_run box27639_12_gram6_left_eq box27639_12_gram6_right_eq box27639_12_gram7_checked box27639_12_gram14_checked

def box27639_12_gram0 : Tree 12 := .split 3 0xa39586b19140 1 9 (126761267470040) box27639_12_gram1 box27639_12_gram6
private theorem box27639_12_gram0_checked : box27639_12_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_12_start = true :=
  Tree.checkToFrom_split_eq box27639_12_gram0_run box27639_12_gram0_left_eq box27639_12_gram0_right_eq box27639_12_gram1_checked box27639_12_gram6_checked

def box27639_12 : CoherenceTree 12 := .box box27639_12_gram0

theorem box27639_12_checked : box27639_12.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27639_12_gram0)
    box27639_12_start_eq box27639_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
