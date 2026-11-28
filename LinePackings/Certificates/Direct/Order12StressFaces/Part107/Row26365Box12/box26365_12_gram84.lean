module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram54_right.bind (run row26365Orientation.signs 1 0xa261))).map Grid.toRows)
private def box26365_12_gram84_run0 : Option (Grid 12) := box26365_12_gram84_run0Rows.map Grid.ofRows
private theorem box26365_12_gram84_run0_eq : (box26365_12_gram54_right.bind (run row26365Orientation.signs 1 0xa261)) = box26365_12_gram84_run0 := by decide +kernel

private theorem box26365_12_gram84_run : box26365_12_gram54_right.bind (run row26365Orientation.signs 1 0xa261) = box26365_12_gram84_run0 :=
  box26365_12_gram84_run0_eq

private def box26365_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram84_run0 0 0 2 4 (-123152357067096) false).map Grid.toRows)
private def box26365_12_gram84_left : Option (Grid 12) := box26365_12_gram84_leftRows.map Grid.ofRows
private theorem box26365_12_gram84_left_eq : splitChild? row26365Orientation.signs box26365_12_gram84_run0 0 0 2 4 (-123152357067096) false = box26365_12_gram84_left := by decide +kernel

private def box26365_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram84_run0 0 0 2 4 (-123152357067096) true).map Grid.toRows)
private def box26365_12_gram84_right : Option (Grid 12) := box26365_12_gram84_rightRows.map Grid.ofRows
private theorem box26365_12_gram84_right_eq : splitChild? row26365Orientation.signs box26365_12_gram84_run0 0 0 2 4 (-123152357067096) true = box26365_12_gram84_right := by decide +kernel

private def box26365_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram84_left.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a8215321a186a165529365a1a251a8215321a186a16565a1a251a821a165529365a1a2515321a186a821a251a1865293a82153219140a1656593a25190416340a186639452939642904260429132a82132402140))).map Grid.toRows)
private def box26365_12_gram85_run0 : Option (Grid 12) := box26365_12_gram85_run0Rows.map Grid.ofRows
private theorem box26365_12_gram85_run0_eq : (box26365_12_gram84_left.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a8215321a186a165529365a1a251a8215321a186a16565a1a251a821a165529365a1a2515321a186a821a251a1865293a82153219140a1656593a25190416340a186639452939642904260429132a82132402140)) = box26365_12_gram85_run0 := by decide +kernel

private def box26365_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram85_run0.bind (run row26365Orientation.signs 25 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a8215321a186a165529365a1a251a8215321a186))).map Grid.toRows)
private def box26365_12_gram85_run32 : Option (Grid 12) := box26365_12_gram85_run32Rows.map Grid.ofRows
private theorem box26365_12_gram85_run32_eq : (box26365_12_gram85_run0.bind (run row26365Orientation.signs 25 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a8215321a186a165529365a1a251a8215321a186)) = box26365_12_gram85_run32 := by decide +kernel

private theorem box26365_12_gram85_run : box26365_12_gram84_left.bind (run row26365Orientation.signs 57 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a8215321a186a165529365a1a251a8215321a186a16565a1a251a821a165529365a1a2515321a186a821a251a1865293a82153219140a1656593a25190416340a186639452939642904260429132a82132402140) = box26365_12_gram85_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a8215321a186a165529365a1a251a8215321a186a16565a1a251a821a165529365a1a2515321a186a821a251a1865293a82153219140a1656593a25190416340a186639452939642904260429132a82132402140 box26365_12_gram85_run0_eq (box26365_12_gram85_run32_eq)

private def box26365_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram85_run32 0 0 2 9 (-128964504984311) false).map Grid.toRows)
private def box26365_12_gram85_left : Option (Grid 12) := box26365_12_gram85_leftRows.map Grid.ofRows
private theorem box26365_12_gram85_left_eq : splitChild? row26365Orientation.signs box26365_12_gram85_run32 0 0 2 9 (-128964504984311) false = box26365_12_gram85_left := by decide +kernel

private def box26365_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram85_run32 0 0 2 9 (-128964504984311) true).map Grid.toRows)
private def box26365_12_gram85_right : Option (Grid 12) := box26365_12_gram85_rightRows.map Grid.ofRows
private theorem box26365_12_gram85_right_eq : splitChild? row26365Orientation.signs box26365_12_gram85_run32 0 0 2 9 (-128964504984311) true = box26365_12_gram85_right := by decide +kernel

private def box26365_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram85_left.bind (run row26365Orientation.signs 32 0x82313290934082a681a6a296a1952194a962a281a861a951934190419140a29782a681a691a5a1952194a953a962a251a3419041a821a3215321a297a386a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a32153219140a297a386a1656394529363929642904265a1a951a251a821))).map Grid.toRows)
private def box26365_12_gram86_run0 : Option (Grid 12) := box26365_12_gram86_run0Rows.map Grid.ofRows
private theorem box26365_12_gram86_run0_eq : (box26365_12_gram85_left.bind (run row26365Orientation.signs 32 0x82313290934082a681a6a296a1952194a962a281a861a951934190419140a29782a681a691a5a1952194a953a962a251a3419041a821a3215321a297a386a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a32153219140a297a386a1656394529363929642904265a1a951a251a821)) = box26365_12_gram86_run0 := by decide +kernel

private def box26365_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram86_run0.bind (run row26365Orientation.signs 31 0x82313290934082a681a6a296a1952194a962a281a861a951934190419140a29782a681a691a5a1952194a953a962a251a3419041a821a3215321a297a386))).map Grid.toRows)
private def box26365_12_gram86_run32 : Option (Grid 12) := box26365_12_gram86_run32Rows.map Grid.ofRows
private theorem box26365_12_gram86_run32_eq : (box26365_12_gram86_run0.bind (run row26365Orientation.signs 31 0x82313290934082a681a6a296a1952194a962a281a861a951934190419140a29782a681a691a5a1952194a953a962a251a3419041a821a3215321a297a386)) = box26365_12_gram86_run32 := by decide +kernel

private theorem box26365_12_gram86_run : box26365_12_gram85_left.bind (run row26365Orientation.signs 63 0x82313290934082a681a6a296a1952194a962a281a861a951934190419140a29782a681a691a5a1952194a953a962a251a3419041a821a3215321a297a386a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a32153219140a297a386a1656394529363929642904265a1a951a251a821) = box26365_12_gram86_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0x82313290934082a681a6a296a1952194a962a281a861a951934190419140a29782a681a691a5a1952194a953a962a251a3419041a821a3215321a297a386a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a32153219140a297a386a1656394529363929642904265a1a951a251a821 box26365_12_gram86_run0_eq (box26365_12_gram86_run32_eq)

def box26365_12_gram86 : Tree 12 := .close 63 0x82313290934082a681a6a296a1952194a962a281a861a951934190419140a29782a681a691a5a1952194a953a962a251a3419041a821a3215321a297a386a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a32153219140a297a386a1656394529363929642904265a1a951a251a821
private theorem box26365_12_gram86_checked : box26365_12_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram86_run (by decide +kernel)

private def box26365_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram85_right.bind (run row26365Orientation.signs 29 0xa195a962a261a951a251a18691a5a195a962a251a821a297a1865293a953a951a251a821a32193409140a386a276639452937692639296429042))).map Grid.toRows)
private def box26365_12_gram87_run0 : Option (Grid 12) := box26365_12_gram87_run0Rows.map Grid.ofRows
private theorem box26365_12_gram87_run0_eq : (box26365_12_gram85_right.bind (run row26365Orientation.signs 29 0xa195a962a261a951a251a18691a5a195a962a251a821a297a1865293a953a951a251a821a32193409140a386a276639452937692639296429042)) = box26365_12_gram87_run0 := by decide +kernel

private theorem box26365_12_gram87_run : box26365_12_gram85_right.bind (run row26365Orientation.signs 29 0xa195a962a261a951a251a18691a5a195a962a251a821a297a1865293a953a951a251a821a32193409140a386a276639452937692639296429042) = box26365_12_gram87_run0 :=
  box26365_12_gram87_run0_eq

def box26365_12_gram87 : Tree 12 := .close 29 0xa195a962a261a951a251a18691a5a195a962a251a821a297a1865293a953a951a251a821a32193409140a386a276639452937692639296429042
private theorem box26365_12_gram87_checked : box26365_12_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram87_run (by decide +kernel)

def box26365_12_gram85 : Tree 12 := .split 57 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a8215321a186a165529365a1a251a8215321a186a16565a1a251a821a165529365a1a2515321a186a821a251a1865293a82153219140a1656593a25190416340a186639452939642904260429132a82132402140 2 9 (-128964504984311) box26365_12_gram86 box26365_12_gram87
private theorem box26365_12_gram85_checked : box26365_12_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram85_run box26365_12_gram85_left_eq box26365_12_gram85_right_eq box26365_12_gram86_checked box26365_12_gram87_checked

private theorem box26365_12_gram88_run : box26365_12_gram84_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram84_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram84_right

private def box26365_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram84_right 0 0 2 9 (-128964504984311) false).map Grid.toRows)
private def box26365_12_gram88_left : Option (Grid 12) := box26365_12_gram88_leftRows.map Grid.ofRows
private theorem box26365_12_gram88_left_eq : splitChild? row26365Orientation.signs box26365_12_gram84_right 0 0 2 9 (-128964504984311) false = box26365_12_gram88_left := by decide +kernel

private def box26365_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram84_right 0 0 2 9 (-128964504984311) true).map Grid.toRows)
private def box26365_12_gram88_right : Option (Grid 12) := box26365_12_gram88_rightRows.map Grid.ofRows
private theorem box26365_12_gram88_right_eq : splitChild? row26365Orientation.signs box26365_12_gram84_right 0 0 2 9 (-128964504984311) true = box26365_12_gram88_right := by decide +kernel

private def box26365_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram88_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_12_gram89_run0 : Option (Grid 12) := box26365_12_gram89_run0Rows.map Grid.ofRows
private theorem box26365_12_gram89_run0_eq : (box26365_12_gram88_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_12_gram89_run0 := by decide +kernel

private theorem box26365_12_gram89_run : box26365_12_gram88_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_12_gram89_run0 :=
  box26365_12_gram89_run0_eq

private def box26365_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram89_run0 0 0 2 4 (-115289225944372) false).map Grid.toRows)
private def box26365_12_gram89_left : Option (Grid 12) := box26365_12_gram89_leftRows.map Grid.ofRows
private theorem box26365_12_gram89_left_eq : splitChild? row26365Orientation.signs box26365_12_gram89_run0 0 0 2 4 (-115289225944372) false = box26365_12_gram89_left := by decide +kernel

private def box26365_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram89_run0 0 0 2 4 (-115289225944372) true).map Grid.toRows)
private def box26365_12_gram89_right : Option (Grid 12) := box26365_12_gram89_rightRows.map Grid.ofRows
private theorem box26365_12_gram89_right_eq : splitChild? row26365Orientation.signs box26365_12_gram89_run0 0 0 2 4 (-115289225944372) true = box26365_12_gram89_right := by decide +kernel

private def box26365_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram89_left.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a821a32153215293a251a297a386a186a953a821a3215321a297a165619465935293a953a951a32153219140a386a1869041a821a276a16563942194a2646593529363929072964276427042913232402140))).map Grid.toRows)
private def box26365_12_gram90_run0 : Option (Grid 12) := box26365_12_gram90_run0Rows.map Grid.ofRows
private theorem box26365_12_gram90_run0_eq : (box26365_12_gram89_left.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a821a32153215293a251a297a386a186a953a821a3215321a297a165619465935293a953a951a32153219140a386a1869041a821a276a16563942194a2646593529363929072964276427042913232402140)) = box26365_12_gram90_run0 := by decide +kernel

private def box26365_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram90_run0.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a821a32153215293a251a297a386a186a953))).map Grid.toRows)
private def box26365_12_gram90_run32 : Option (Grid 12) := box26365_12_gram90_run32Rows.map Grid.ofRows
private theorem box26365_12_gram90_run32_eq : (box26365_12_gram90_run0.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a821a32153215293a251a297a386a186a953)) = box26365_12_gram90_run32 := by decide +kernel

private def box26365_12_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram90_run32.bind (run row26365Orientation.signs 12 0xa297a386a186a165a95365a1a251a821a321a297a386a186))).map Grid.toRows)
private def box26365_12_gram90_run64 : Option (Grid 12) := box26365_12_gram90_run64Rows.map Grid.ofRows
private theorem box26365_12_gram90_run64_eq : (box26365_12_gram90_run32.bind (run row26365Orientation.signs 12 0xa297a386a186a165a95365a1a251a821a321a297a386a186)) = box26365_12_gram90_run64 := by decide +kernel

private theorem box26365_12_gram90_run : box26365_12_gram89_left.bind (run row26365Orientation.signs 76 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a821a32153215293a251a297a386a186a953a821a3215321a297a165619465935293a953a951a32153219140a386a1869041a821a276a16563942194a2646593529363929072964276427042913232402140) = box26365_12_gram90_run64 :=
  run_from_eq row26365Orientation.signs 32 44 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a821a32153215293a251a297a386a186a953a821a3215321a297a165619465935293a953a951a32153219140a386a1869041a821a276a16563942194a2646593529363929072964276427042913232402140 box26365_12_gram90_run0_eq (run_from_eq row26365Orientation.signs 32 12 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a821a32153215293a251a297a386a186a953 box26365_12_gram90_run32_eq (box26365_12_gram90_run64_eq))

private def box26365_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram90_run64 0 0 2 9 (-134652079623192) false).map Grid.toRows)
private def box26365_12_gram90_left : Option (Grid 12) := box26365_12_gram90_leftRows.map Grid.ofRows
private theorem box26365_12_gram90_left_eq : splitChild? row26365Orientation.signs box26365_12_gram90_run64 0 0 2 9 (-134652079623192) false = box26365_12_gram90_left := by decide +kernel

private def box26365_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram90_run64 0 0 2 9 (-134652079623192) true).map Grid.toRows)
private def box26365_12_gram90_right : Option (Grid 12) := box26365_12_gram90_rightRows.map Grid.ofRows
private theorem box26365_12_gram90_right_eq : splitChild? row26365Orientation.signs box26365_12_gram90_run64 0 0 2 9 (-134652079623192) true = box26365_12_gram90_right := by decide +kernel

private def box26365_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram90_left.bind (run row26365Orientation.signs 32 0x91a6a18691a5a1956194a962a951a251a297a18691a5a19561945293a953a962a251a821a32153219140a297a386a1866394619421945293a95363929072a9629642a251a821a321))).map Grid.toRows)
private def box26365_12_gram91_run0 : Option (Grid 12) := box26365_12_gram91_run0Rows.map Grid.ofRows
private theorem box26365_12_gram91_run0_eq : (box26365_12_gram90_left.bind (run row26365Orientation.signs 32 0x91a6a18691a5a1956194a962a951a251a297a18691a5a19561945293a953a962a251a821a32153219140a297a386a1866394619421945293a95363929072a9629642a251a821a321)) = box26365_12_gram91_run0 := by decide +kernel

private def box26365_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram91_run0.bind (run row26365Orientation.signs 4 0x91a6a18691a5a195))).map Grid.toRows)
private def box26365_12_gram91_run32 : Option (Grid 12) := box26365_12_gram91_run32Rows.map Grid.ofRows
private theorem box26365_12_gram91_run32_eq : (box26365_12_gram91_run0.bind (run row26365Orientation.signs 4 0x91a6a18691a5a195)) = box26365_12_gram91_run32 := by decide +kernel

private theorem box26365_12_gram91_run : box26365_12_gram90_left.bind (run row26365Orientation.signs 36 0x91a6a18691a5a1956194a962a951a251a297a18691a5a19561945293a953a962a251a821a32153219140a297a386a1866394619421945293a95363929072a9629642a251a821a321) = box26365_12_gram91_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0x91a6a18691a5a1956194a962a951a251a297a18691a5a19561945293a953a962a251a821a32153219140a297a386a1866394619421945293a95363929072a9629642a251a821a321 box26365_12_gram91_run0_eq (box26365_12_gram91_run32_eq)

def box26365_12_gram91 : Tree 12 := .close 36 0x91a6a18691a5a1956194a962a951a251a297a18691a5a19561945293a953a962a251a821a32153219140a297a386a1866394619421945293a95363929072a9629642a251a821a321
private theorem box26365_12_gram91_checked : box26365_12_gram91.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram90_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram91_run (by decide +kernel)

private def box26365_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram90_right.bind (run row26365Orientation.signs 22 0x80318021214081a6a19561942194a962a251a8219140a186a27691a561942194529376929072a9629642a251))).map Grid.toRows)
private def box26365_12_gram92_run0 : Option (Grid 12) := box26365_12_gram92_run0Rows.map Grid.ofRows
private theorem box26365_12_gram92_run0_eq : (box26365_12_gram90_right.bind (run row26365Orientation.signs 22 0x80318021214081a6a19561942194a962a251a8219140a186a27691a561942194529376929072a9629642a251)) = box26365_12_gram92_run0 := by decide +kernel

private theorem box26365_12_gram92_run : box26365_12_gram90_right.bind (run row26365Orientation.signs 22 0x80318021214081a6a19561942194a962a251a8219140a186a27691a561942194529376929072a9629642a251) = box26365_12_gram92_run0 :=
  box26365_12_gram92_run0_eq

def box26365_12_gram92 : Tree 12 := .close 22 0x80318021214081a6a19561942194a962a251a8219140a186a27691a561942194529376929072a9629642a251
private theorem box26365_12_gram92_checked : box26365_12_gram92.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram92_run (by decide +kernel)

def box26365_12_gram90 : Tree 12 := .split 76 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a821a32153215293a251a297a386a186a953a821a3215321a297a165619465935293a953a951a32153219140a386a1869041a821a276a16563942194a2646593529363929072964276427042913232402140 2 9 (-134652079623192) box26365_12_gram91 box26365_12_gram92
private theorem box26365_12_gram90_checked : box26365_12_gram90.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram89_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram90_run box26365_12_gram90_left_eq box26365_12_gram90_right_eq box26365_12_gram91_checked box26365_12_gram92_checked

private def box26365_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram89_right.bind (run row26365Orientation.signs 6 0x409790747420709290427042))).map Grid.toRows)
private def box26365_12_gram93_run0 : Option (Grid 12) := box26365_12_gram93_run0Rows.map Grid.ofRows
private theorem box26365_12_gram93_run0_eq : (box26365_12_gram89_right.bind (run row26365Orientation.signs 6 0x409790747420709290427042)) = box26365_12_gram93_run0 := by decide +kernel

private theorem box26365_12_gram93_run : box26365_12_gram89_right.bind (run row26365Orientation.signs 6 0x409790747420709290427042) = box26365_12_gram93_run0 :=
  box26365_12_gram93_run0_eq

def box26365_12_gram93 : Tree 12 := .close 6 0x409790747420709290427042
private theorem box26365_12_gram93_checked : box26365_12_gram93.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram93_run (by decide +kernel)

def box26365_12_gram89 : Tree 12 := .split 1 0x7492 2 4 (-115289225944372) box26365_12_gram90 box26365_12_gram93
private theorem box26365_12_gram89_checked : box26365_12_gram89.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram88_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram89_run box26365_12_gram89_left_eq box26365_12_gram89_right_eq box26365_12_gram90_checked box26365_12_gram93_checked

private def box26365_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram88_right.bind (run row26365Orientation.signs 8 0x9072a061709676926092964290429132))).map Grid.toRows)
private def box26365_12_gram94_run0 : Option (Grid 12) := box26365_12_gram94_run0Rows.map Grid.ofRows
private theorem box26365_12_gram94_run0_eq : (box26365_12_gram88_right.bind (run row26365Orientation.signs 8 0x9072a061709676926092964290429132)) = box26365_12_gram94_run0 := by decide +kernel

private theorem box26365_12_gram94_run : box26365_12_gram88_right.bind (run row26365Orientation.signs 8 0x9072a061709676926092964290429132) = box26365_12_gram94_run0 :=
  box26365_12_gram94_run0_eq

private def box26365_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram94_run0 0 0 2 4 (-115289225944372) false).map Grid.toRows)
private def box26365_12_gram94_left : Option (Grid 12) := box26365_12_gram94_leftRows.map Grid.ofRows
private theorem box26365_12_gram94_left_eq : splitChild? row26365Orientation.signs box26365_12_gram94_run0 0 0 2 4 (-115289225944372) false = box26365_12_gram94_left := by decide +kernel

private def box26365_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram94_run0 0 0 2 4 (-115289225944372) true).map Grid.toRows)
private def box26365_12_gram94_right : Option (Grid 12) := box26365_12_gram94_rightRows.map Grid.ofRows
private theorem box26365_12_gram94_right_eq : splitChild? row26365Orientation.signs box26365_12_gram94_run0 0 0 2 4 (-115289225944372) true = box26365_12_gram94_right := by decide +kernel

private def box26365_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram94_left.bind (run row26365Orientation.signs 23 0xa195a962a2512140a186a27621948143a8427642846091406140a276529380437692749260929642904284323240))).map Grid.toRows)
private def box26365_12_gram95_run0 : Option (Grid 12) := box26365_12_gram95_run0Rows.map Grid.ofRows
private theorem box26365_12_gram95_run0_eq : (box26365_12_gram94_left.bind (run row26365Orientation.signs 23 0xa195a962a2512140a186a27621948143a8427642846091406140a276529380437692749260929642904284323240)) = box26365_12_gram95_run0 := by decide +kernel

private theorem box26365_12_gram95_run : box26365_12_gram94_left.bind (run row26365Orientation.signs 23 0xa195a962a2512140a186a27621948143a8427642846091406140a276529380437692749260929642904284323240) = box26365_12_gram95_run0 :=
  box26365_12_gram95_run0_eq

def box26365_12_gram95 : Tree 12 := .close 23 0xa195a962a2512140a186a27621948143a8427642846091406140a276529380437692749260929642904284323240
private theorem box26365_12_gram95_checked : box26365_12_gram95.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram95_run (by decide +kernel)

private def box26365_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram94_right.bind (run row26365Orientation.signs 18 0xa186a1958143a8428432a96096403240914061403210a076219476927092964290426042))).map Grid.toRows)
private def box26365_12_gram96_run0 : Option (Grid 12) := box26365_12_gram96_run0Rows.map Grid.ofRows
private theorem box26365_12_gram96_run0_eq : (box26365_12_gram94_right.bind (run row26365Orientation.signs 18 0xa186a1958143a8428432a96096403240914061403210a076219476927092964290426042)) = box26365_12_gram96_run0 := by decide +kernel

private theorem box26365_12_gram96_run : box26365_12_gram94_right.bind (run row26365Orientation.signs 18 0xa186a1958143a8428432a96096403240914061403210a076219476927092964290426042) = box26365_12_gram96_run0 :=
  box26365_12_gram96_run0_eq

def box26365_12_gram96 : Tree 12 := .close 18 0xa186a1958143a8428432a96096403240914061403210a076219476927092964290426042
private theorem box26365_12_gram96_checked : box26365_12_gram96.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram96_run (by decide +kernel)

def box26365_12_gram94 : Tree 12 := .split 8 0x9072a061709676926092964290429132 2 4 (-115289225944372) box26365_12_gram95 box26365_12_gram96
private theorem box26365_12_gram94_checked : box26365_12_gram94.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram88_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram94_run box26365_12_gram94_left_eq box26365_12_gram94_right_eq box26365_12_gram95_checked box26365_12_gram96_checked

def box26365_12_gram88 : Tree 12 := .split 0 0x0 2 9 (-128964504984311) box26365_12_gram89 box26365_12_gram94
private theorem box26365_12_gram88_checked : box26365_12_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram84_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram88_run box26365_12_gram88_left_eq box26365_12_gram88_right_eq box26365_12_gram89_checked box26365_12_gram94_checked

def box26365_12_gram84 : Tree 12 := .split 1 0xa261 2 4 (-123152357067096) box26365_12_gram85 box26365_12_gram88
theorem box26365_12_gram84_checked : box26365_12_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram84_run box26365_12_gram84_left_eq box26365_12_gram84_right_eq box26365_12_gram85_checked box26365_12_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
