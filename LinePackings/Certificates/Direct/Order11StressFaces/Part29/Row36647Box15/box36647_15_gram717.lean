module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram685_right.bind (run row36647Orientation.signs 3 0x749674657652))).map Grid.toRows)
private def box36647_15_gram717_run0 : Option (Grid 11) := box36647_15_gram717_run0Rows.map Grid.ofRows
private theorem box36647_15_gram717_run0_eq : (box36647_15_gram685_right.bind (run row36647Orientation.signs 3 0x749674657652)) = box36647_15_gram717_run0 := by decide +kernel

private theorem box36647_15_gram717_run : box36647_15_gram685_right.bind (run row36647Orientation.signs 3 0x749674657652) = box36647_15_gram717_run0 :=
  box36647_15_gram717_run0_eq

private def box36647_15_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram717_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram717_left : Option (Grid 11) := box36647_15_gram717_leftRows.map Grid.ofRows
private theorem box36647_15_gram717_left_eq : splitChild? row36647Orientation.signs box36647_15_gram717_run0 0 0 4 5 (16915968338578) false = box36647_15_gram717_left := by decide +kernel

private def box36647_15_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram717_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram717_right : Option (Grid 11) := box36647_15_gram717_rightRows.map Grid.ofRows
private theorem box36647_15_gram717_right_eq : splitChild? row36647Orientation.signs box36647_15_gram717_run0 0 0 4 5 (16915968338578) true = box36647_15_gram717_right := by decide +kernel

private def box36647_15_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram717_left.bind (run row36647Orientation.signs 7 0xa0624051a2656594506260525041))).map Grid.toRows)
private def box36647_15_gram718_run0 : Option (Grid 11) := box36647_15_gram718_run0Rows.map Grid.ofRows
private theorem box36647_15_gram718_run0_eq : (box36647_15_gram717_left.bind (run row36647Orientation.signs 7 0xa0624051a2656594506260525041)) = box36647_15_gram718_run0 := by decide +kernel

private theorem box36647_15_gram718_run : box36647_15_gram717_left.bind (run row36647Orientation.signs 7 0xa0624051a2656594506260525041) = box36647_15_gram718_run0 :=
  box36647_15_gram718_run0_eq

private def box36647_15_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram718_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram718_left : Option (Grid 11) := box36647_15_gram718_leftRows.map Grid.ofRows
private theorem box36647_15_gram718_left_eq : splitChild? row36647Orientation.signs box36647_15_gram718_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram718_left := by decide +kernel

private def box36647_15_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram718_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram718_right : Option (Grid 11) := box36647_15_gram718_rightRows.map Grid.ofRows
private theorem box36647_15_gram718_right_eq : splitChild? row36647Orientation.signs box36647_15_gram718_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram718_right := by decide +kernel

private def box36647_15_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram718_left.bind (run row36647Orientation.signs 8 0x904140515062605282306194a9649854915485a682a64276a2658694659498649564))).map Grid.toRows)
private def box36647_15_gram719_run0 : Option (Grid 11) := box36647_15_gram719_run0Rows.map Grid.ofRows
private theorem box36647_15_gram719_run0_eq : (box36647_15_gram718_left.bind (run row36647Orientation.signs 8 0x904140515062605282306194a9649854915485a682a64276a2658694659498649564)) = box36647_15_gram719_run0 := by decide +kernel

private def box36647_15_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram719_run0.bind (run row36647Orientation.signs 8 0x904140515062605282306194a96498549154))).map Grid.toRows)
private def box36647_15_gram719_run8 : Option (Grid 11) := box36647_15_gram719_run8Rows.map Grid.ofRows
private theorem box36647_15_gram719_run8_eq : (box36647_15_gram719_run0.bind (run row36647Orientation.signs 8 0x904140515062605282306194a96498549154)) = box36647_15_gram719_run8 := by decide +kernel

private def box36647_15_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram719_run8.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_15_gram719_run16 : Option (Grid 11) := box36647_15_gram719_run16Rows.map Grid.ofRows
private theorem box36647_15_gram719_run16_eq : (box36647_15_gram719_run8.bind (run row36647Orientation.signs 1 0x9041)) = box36647_15_gram719_run16 := by decide +kernel

private theorem box36647_15_gram719_run : box36647_15_gram718_left.bind (run row36647Orientation.signs 17 0x904140515062605282306194a9649854915485a682a64276a2658694659498649564) = box36647_15_gram719_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x904140515062605282306194a9649854915485a682a64276a2658694659498649564 box36647_15_gram719_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x904140515062605282306194a96498549154 box36647_15_gram719_run8_eq (box36647_15_gram719_run16_eq))

private def box36647_15_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram719_run16 0 0 5 6 (187202363888839) false).map Grid.toRows)
private def box36647_15_gram719_left : Option (Grid 11) := box36647_15_gram719_leftRows.map Grid.ofRows
private theorem box36647_15_gram719_left_eq : splitChild? row36647Orientation.signs box36647_15_gram719_run16 0 0 5 6 (187202363888839) false = box36647_15_gram719_left := by decide +kernel

private def box36647_15_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram719_run16 0 0 5 6 (187202363888839) true).map Grid.toRows)
private def box36647_15_gram719_right : Option (Grid 11) := box36647_15_gram719_rightRows.map Grid.ofRows
private theorem box36647_15_gram719_right_eq : splitChild? row36647Orientation.signs box36647_15_gram719_run16 0 0 5 6 (187202363888839) true = box36647_15_gram719_right := by decide +kernel

private def box36647_15_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram719_left.bind (run row36647Orientation.signs 8 0xa654a482823082a98095985432a185a9317676a521a5a175a9646354a752a765a465a26542657165))).map Grid.toRows)
private def box36647_15_gram720_run0 : Option (Grid 11) := box36647_15_gram720_run0Rows.map Grid.ofRows
private theorem box36647_15_gram720_run0_eq : (box36647_15_gram719_left.bind (run row36647Orientation.signs 8 0xa654a482823082a98095985432a185a9317676a521a5a175a9646354a752a765a465a26542657165)) = box36647_15_gram720_run0 := by decide +kernel

private def box36647_15_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram720_run0.bind (run row36647Orientation.signs 8 0xa654a482823082a98095985432a185a9317676a521a5a175))).map Grid.toRows)
private def box36647_15_gram720_run8 : Option (Grid 11) := box36647_15_gram720_run8Rows.map Grid.ofRows
private theorem box36647_15_gram720_run8_eq : (box36647_15_gram720_run0.bind (run row36647Orientation.signs 8 0xa654a482823082a98095985432a185a9317676a521a5a175)) = box36647_15_gram720_run8 := by decide +kernel

private def box36647_15_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram720_run8.bind (run row36647Orientation.signs 4 0xa654a482823082a9))).map Grid.toRows)
private def box36647_15_gram720_run16 : Option (Grid 11) := box36647_15_gram720_run16Rows.map Grid.ofRows
private theorem box36647_15_gram720_run16_eq : (box36647_15_gram720_run8.bind (run row36647Orientation.signs 4 0xa654a482823082a9)) = box36647_15_gram720_run16 := by decide +kernel

private theorem box36647_15_gram720_run : box36647_15_gram719_left.bind (run row36647Orientation.signs 20 0xa654a482823082a98095985432a185a9317676a521a5a175a9646354a752a765a465a26542657165) = box36647_15_gram720_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa654a482823082a98095985432a185a9317676a521a5a175a9646354a752a765a465a26542657165 box36647_15_gram720_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa654a482823082a98095985432a185a9317676a521a5a175 box36647_15_gram720_run8_eq (box36647_15_gram720_run16_eq))

def box36647_15_gram720 : Tree 11 := .close 20 0xa654a482823082a98095985432a185a9317676a521a5a175a9646354a752a765a465a26542657165
private theorem box36647_15_gram720_checked : box36647_15_gram720.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram719_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram720_run (by decide +kernel)

private def box36647_15_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram719_right.bind (run row36647Orientation.signs 8 0xa083a372a0728072a752874232a17041a321327082a992763176217672a576958095a7657465a2654265716595646354506260525061))).map Grid.toRows)
private def box36647_15_gram721_run0 : Option (Grid 11) := box36647_15_gram721_run0Rows.map Grid.ofRows
private theorem box36647_15_gram721_run0_eq : (box36647_15_gram719_right.bind (run row36647Orientation.signs 8 0xa083a372a0728072a752874232a17041a321327082a992763176217672a576958095a7657465a2654265716595646354506260525061)) = box36647_15_gram721_run0 := by decide +kernel

private def box36647_15_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram721_run0.bind (run row36647Orientation.signs 8 0xa083a372a0728072a752874232a17041a321327082a992763176217672a576958095a7657465))).map Grid.toRows)
private def box36647_15_gram721_run8 : Option (Grid 11) := box36647_15_gram721_run8Rows.map Grid.ofRows
private theorem box36647_15_gram721_run8_eq : (box36647_15_gram721_run0.bind (run row36647Orientation.signs 8 0xa083a372a0728072a752874232a17041a321327082a992763176217672a576958095a7657465)) = box36647_15_gram721_run8 := by decide +kernel

private def box36647_15_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram721_run8.bind (run row36647Orientation.signs 8 0xa083a372a0728072a752874232a17041a321327082a9))).map Grid.toRows)
private def box36647_15_gram721_run16 : Option (Grid 11) := box36647_15_gram721_run16Rows.map Grid.ofRows
private theorem box36647_15_gram721_run16_eq : (box36647_15_gram721_run8.bind (run row36647Orientation.signs 8 0xa083a372a0728072a752874232a17041a321327082a9)) = box36647_15_gram721_run16 := by decide +kernel

private def box36647_15_gram721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram721_run16.bind (run row36647Orientation.signs 3 0xa083a372a072))).map Grid.toRows)
private def box36647_15_gram721_run24 : Option (Grid 11) := box36647_15_gram721_run24Rows.map Grid.ofRows
private theorem box36647_15_gram721_run24_eq : (box36647_15_gram721_run16.bind (run row36647Orientation.signs 3 0xa083a372a072)) = box36647_15_gram721_run24 := by decide +kernel

private theorem box36647_15_gram721_run : box36647_15_gram719_right.bind (run row36647Orientation.signs 27 0xa083a372a0728072a752874232a17041a321327082a992763176217672a576958095a7657465a2654265716595646354506260525061) = box36647_15_gram721_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa083a372a0728072a752874232a17041a321327082a992763176217672a576958095a7657465a2654265716595646354506260525061 box36647_15_gram721_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa083a372a0728072a752874232a17041a321327082a992763176217672a576958095a7657465 box36647_15_gram721_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa083a372a0728072a752874232a17041a321327082a9 box36647_15_gram721_run16_eq (box36647_15_gram721_run24_eq)))

def box36647_15_gram721 : Tree 11 := .close 27 0xa083a372a0728072a752874232a17041a321327082a992763176217672a576958095a7657465a2654265716595646354506260525061
private theorem box36647_15_gram721_checked : box36647_15_gram721.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram719_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram721_run (by decide +kernel)

def box36647_15_gram719 : Tree 11 := .split 17 0x904140515062605282306194a9649854915485a682a64276a2658694659498649564 5 6 (187202363888839) box36647_15_gram720 box36647_15_gram721
private theorem box36647_15_gram719_checked : box36647_15_gram719.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram718_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram719_run box36647_15_gram719_left_eq box36647_15_gram719_right_eq box36647_15_gram720_checked box36647_15_gram721_checked

private def box36647_15_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram718_right.bind (run row36647Orientation.signs 7 0x82306194a9649154a46598649564))).map Grid.toRows)
private def box36647_15_gram722_run0 : Option (Grid 11) := box36647_15_gram722_run0Rows.map Grid.ofRows
private theorem box36647_15_gram722_run0_eq : (box36647_15_gram718_right.bind (run row36647Orientation.signs 7 0x82306194a9649154a46598649564)) = box36647_15_gram722_run0 := by decide +kernel

private theorem box36647_15_gram722_run : box36647_15_gram718_right.bind (run row36647Orientation.signs 7 0x82306194a9649154a46598649564) = box36647_15_gram722_run0 :=
  box36647_15_gram722_run0_eq

private def box36647_15_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram722_run0 0 0 5 6 (188463954816610) false).map Grid.toRows)
private def box36647_15_gram722_left : Option (Grid 11) := box36647_15_gram722_leftRows.map Grid.ofRows
private theorem box36647_15_gram722_left_eq : splitChild? row36647Orientation.signs box36647_15_gram722_run0 0 0 5 6 (188463954816610) false = box36647_15_gram722_left := by decide +kernel

private def box36647_15_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram722_run0 0 0 5 6 (188463954816610) true).map Grid.toRows)
private def box36647_15_gram722_right : Option (Grid 11) := box36647_15_gram722_rightRows.map Grid.ofRows
private theorem box36647_15_gram722_right_eq : splitChild? row36647Orientation.signs box36647_15_gram722_run0 0 0 5 6 (188463954816610) true = box36647_15_gram722_right := by decide +kernel

private def box36647_15_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram722_left.bind (run row36647Orientation.signs 8 0x43a89041a32185a93176985421546372327085a676a5a17586a4a964a7527061405182a6a765a465a2654265716550626052))).map Grid.toRows)
private def box36647_15_gram723_run0 : Option (Grid 11) := box36647_15_gram723_run0Rows.map Grid.ofRows
private theorem box36647_15_gram723_run0_eq : (box36647_15_gram722_left.bind (run row36647Orientation.signs 8 0x43a89041a32185a93176985421546372327085a676a5a17586a4a964a7527061405182a6a765a465a2654265716550626052)) = box36647_15_gram723_run0 := by decide +kernel

private def box36647_15_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram723_run0.bind (run row36647Orientation.signs 8 0x43a89041a32185a93176985421546372327085a676a5a17586a4a964a75270614051))).map Grid.toRows)
private def box36647_15_gram723_run8 : Option (Grid 11) := box36647_15_gram723_run8Rows.map Grid.ofRows
private theorem box36647_15_gram723_run8_eq : (box36647_15_gram723_run0.bind (run row36647Orientation.signs 8 0x43a89041a32185a93176985421546372327085a676a5a17586a4a964a75270614051)) = box36647_15_gram723_run8 := by decide +kernel

private def box36647_15_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram723_run8.bind (run row36647Orientation.signs 8 0x43a89041a32185a931769854215463723270))).map Grid.toRows)
private def box36647_15_gram723_run16 : Option (Grid 11) := box36647_15_gram723_run16Rows.map Grid.ofRows
private theorem box36647_15_gram723_run16_eq : (box36647_15_gram723_run8.bind (run row36647Orientation.signs 8 0x43a89041a32185a931769854215463723270)) = box36647_15_gram723_run16 := by decide +kernel

private def box36647_15_gram723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram723_run16.bind (run row36647Orientation.signs 1 0x43a8))).map Grid.toRows)
private def box36647_15_gram723_run24 : Option (Grid 11) := box36647_15_gram723_run24Rows.map Grid.ofRows
private theorem box36647_15_gram723_run24_eq : (box36647_15_gram723_run16.bind (run row36647Orientation.signs 1 0x43a8)) = box36647_15_gram723_run24 := by decide +kernel

private theorem box36647_15_gram723_run : box36647_15_gram722_left.bind (run row36647Orientation.signs 25 0x43a89041a32185a93176985421546372327085a676a5a17586a4a964a7527061405182a6a765a465a2654265716550626052) = box36647_15_gram723_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x43a89041a32185a93176985421546372327085a676a5a17586a4a964a7527061405182a6a765a465a2654265716550626052 box36647_15_gram723_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x43a89041a32185a93176985421546372327085a676a5a17586a4a964a75270614051 box36647_15_gram723_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x43a89041a32185a931769854215463723270 box36647_15_gram723_run16_eq (box36647_15_gram723_run24_eq)))

private def box36647_15_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram723_run24 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram723_left : Option (Grid 11) := box36647_15_gram723_leftRows.map Grid.ofRows
private theorem box36647_15_gram723_left_eq : splitChild? row36647Orientation.signs box36647_15_gram723_run24 0 0 4 5 (10776648116988) false = box36647_15_gram723_left := by decide +kernel

private def box36647_15_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram723_run24 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram723_right : Option (Grid 11) := box36647_15_gram723_rightRows.map Grid.ofRows
private theorem box36647_15_gram723_right_eq : splitChild? row36647Orientation.signs box36647_15_gram723_run24 0 0 4 5 (10776648116988) true = box36647_15_gram723_right := by decide +kernel

private def box36647_15_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram723_left.bind (run row36647Orientation.signs 8 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095a175a46542659564985492549154815471546154215490546052405274515041))).map Grid.toRows)
private def box36647_15_gram724_run0 : Option (Grid 11) := box36647_15_gram724_run0Rows.map Grid.ofRows
private theorem box36647_15_gram724_run0_eq : (box36647_15_gram723_left.bind (run row36647Orientation.signs 8 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095a175a46542659564985492549154815471546154215490546052405274515041)) = box36647_15_gram724_run0 := by decide +kernel

private def box36647_15_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram724_run0.bind (run row36647Orientation.signs 8 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095a175a465426595649854925491548154))).map Grid.toRows)
private def box36647_15_gram724_run8 : Option (Grid 11) := box36647_15_gram724_run8Rows.map Grid.ofRows
private theorem box36647_15_gram724_run8_eq : (box36647_15_gram724_run0.bind (run row36647Orientation.signs 8 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095a175a465426595649854925491548154)) = box36647_15_gram724_run8 := by decide +kernel

private def box36647_15_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram724_run8.bind (run row36647Orientation.signs 8 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095))).map Grid.toRows)
private def box36647_15_gram724_run16 : Option (Grid 11) := box36647_15_gram724_run16Rows.map Grid.ofRows
private theorem box36647_15_gram724_run16_eq : (box36647_15_gram724_run8.bind (run row36647Orientation.signs 8 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095)) = box36647_15_gram724_run16 := by decide +kernel

private def box36647_15_gram724_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram724_run16.bind (run row36647Orientation.signs 8 0xa120a098a9649854215490548054a083a4825062))).map Grid.toRows)
private def box36647_15_gram724_run24 : Option (Grid 11) := box36647_15_gram724_run24Rows.map Grid.ofRows
private theorem box36647_15_gram724_run24_eq : (box36647_15_gram724_run16.bind (run row36647Orientation.signs 8 0xa120a098a9649854215490548054a083a4825062)) = box36647_15_gram724_run24 := by decide +kernel

private def box36647_15_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram724_run24.bind (run row36647Orientation.signs 2 0xa120a098))).map Grid.toRows)
private def box36647_15_gram724_run32 : Option (Grid 11) := box36647_15_gram724_run32Rows.map Grid.ofRows
private theorem box36647_15_gram724_run32_eq : (box36647_15_gram724_run24.bind (run row36647Orientation.signs 2 0xa120a098)) = box36647_15_gram724_run32 := by decide +kernel

private theorem box36647_15_gram724_run : box36647_15_gram723_left.bind (run row36647Orientation.signs 34 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095a175a46542659564985492549154815471546154215490546052405274515041) = box36647_15_gram724_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095a175a46542659564985492549154815471546154215490546052405274515041 box36647_15_gram724_run0_eq (run_from_eq row36647Orientation.signs 8 18 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095a175a465426595649854925491548154 box36647_15_gram724_run8_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095 box36647_15_gram724_run16_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a098a9649854215490548054a083a4825062 box36647_15_gram724_run24_eq (box36647_15_gram724_run32_eq))))

def box36647_15_gram724 : Tree 11 := .close 34 0xa120a098a9649854215490548054a083a48250629041a3218210421085a982a931768095a175a46542659564985492549154815471546154215490546052405274515041
private theorem box36647_15_gram724_checked : box36647_15_gram724.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram723_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram724_run (by decide +kernel)

private def box36647_15_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram723_right.bind (run row36647Orientation.signs 8 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a982a943a88095a465426581949564985491548154506260524052a34242515041))).map Grid.toRows)
private def box36647_15_gram725_run0 : Option (Grid 11) := box36647_15_gram725_run0Rows.map Grid.ofRows
private theorem box36647_15_gram725_run0_eq : (box36647_15_gram723_right.bind (run row36647Orientation.signs 8 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a982a943a88095a465426581949564985491548154506260524052a34242515041)) = box36647_15_gram725_run0 := by decide +kernel

private def box36647_15_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram725_run0.bind (run row36647Orientation.signs 8 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a982a943a88095a4654265819495649854))).map Grid.toRows)
private def box36647_15_gram725_run8 : Option (Grid 11) := box36647_15_gram725_run8Rows.map Grid.ofRows
private theorem box36647_15_gram725_run8_eq : (box36647_15_gram725_run0.bind (run row36647Orientation.signs 8 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a982a943a88095a4654265819495649854)) = box36647_15_gram725_run8 := by decide +kernel

private def box36647_15_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram725_run8.bind (run row36647Orientation.signs 8 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a9))).map Grid.toRows)
private def box36647_15_gram725_run16 : Option (Grid 11) := box36647_15_gram725_run16Rows.map Grid.ofRows
private theorem box36647_15_gram725_run16_eq : (box36647_15_gram725_run8.bind (run row36647Orientation.signs 8 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a9)) = box36647_15_gram725_run16 := by decide +kernel

private def box36647_15_gram725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram725_run16.bind (run row36647Orientation.signs 8 0xa210a0988096216586a4a1946194a9649854))).map Grid.toRows)
private def box36647_15_gram725_run24 : Option (Grid 11) := box36647_15_gram725_run24Rows.map Grid.ofRows
private theorem box36647_15_gram725_run24_eq : (box36647_15_gram725_run16.bind (run row36647Orientation.signs 8 0xa210a0988096216586a4a1946194a9649854)) = box36647_15_gram725_run24 := by decide +kernel

private def box36647_15_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram725_run24.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_15_gram725_run32 : Option (Grid 11) := box36647_15_gram725_run32Rows.map Grid.ofRows
private theorem box36647_15_gram725_run32_eq : (box36647_15_gram725_run24.bind (run row36647Orientation.signs 1 0xa210)) = box36647_15_gram725_run32 := by decide +kernel

private theorem box36647_15_gram725_run : box36647_15_gram723_right.bind (run row36647Orientation.signs 33 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a982a943a88095a465426581949564985491548154506260524052a34242515041) = box36647_15_gram725_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a982a943a88095a465426581949564985491548154506260524052a34242515041 box36647_15_gram725_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a982a943a88095a4654265819495649854 box36647_15_gram725_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a9 box36647_15_gram725_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a0988096216586a4a1946194a9649854 box36647_15_gram725_run24_eq (box36647_15_gram725_run32_eq))))

def box36647_15_gram725 : Tree 11 := .close 33 0xa210a0988096216586a4a1946194a96498549154a083a482a342a0619041821085a982a943a88095a465426581949564985491548154506260524052a34242515041
private theorem box36647_15_gram725_checked : box36647_15_gram725.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram723_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram725_run (by decide +kernel)

def box36647_15_gram723 : Tree 11 := .split 25 0x43a89041a32185a93176985421546372327085a676a5a17586a4a964a7527061405182a6a765a465a2654265716550626052 4 5 (10776648116988) box36647_15_gram724 box36647_15_gram725
private theorem box36647_15_gram723_checked : box36647_15_gram723.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram722_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram723_run box36647_15_gram723_left_eq box36647_15_gram723_right_eq box36647_15_gram724_checked box36647_15_gram725_checked

private def box36647_15_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram722_right.bind (run row36647Orientation.signs 8 0x30a880a7a0838073a372a072a75287427041a321327082a982a692764276317672a5a275a965a7657465a265426571657065956476526052))).map Grid.toRows)
private def box36647_15_gram726_run0 : Option (Grid 11) := box36647_15_gram726_run0Rows.map Grid.ofRows
private theorem box36647_15_gram726_run0_eq : (box36647_15_gram722_right.bind (run row36647Orientation.signs 8 0x30a880a7a0838073a372a072a75287427041a321327082a982a692764276317672a5a275a965a7657465a265426571657065956476526052)) = box36647_15_gram726_run0 := by decide +kernel

private def box36647_15_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram726_run0.bind (run row36647Orientation.signs 8 0x30a880a7a0838073a372a072a75287427041a321327082a982a692764276317672a5a275a965a765))).map Grid.toRows)
private def box36647_15_gram726_run8 : Option (Grid 11) := box36647_15_gram726_run8Rows.map Grid.ofRows
private theorem box36647_15_gram726_run8_eq : (box36647_15_gram726_run0.bind (run row36647Orientation.signs 8 0x30a880a7a0838073a372a072a75287427041a321327082a982a692764276317672a5a275a965a765)) = box36647_15_gram726_run8 := by decide +kernel

private def box36647_15_gram726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram726_run8.bind (run row36647Orientation.signs 8 0x30a880a7a0838073a372a072a75287427041a321327082a9))).map Grid.toRows)
private def box36647_15_gram726_run16 : Option (Grid 11) := box36647_15_gram726_run16Rows.map Grid.ofRows
private theorem box36647_15_gram726_run16_eq : (box36647_15_gram726_run8.bind (run row36647Orientation.signs 8 0x30a880a7a0838073a372a072a75287427041a321327082a9)) = box36647_15_gram726_run16 := by decide +kernel

private def box36647_15_gram726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram726_run16.bind (run row36647Orientation.signs 4 0x30a880a7a0838073))).map Grid.toRows)
private def box36647_15_gram726_run24 : Option (Grid 11) := box36647_15_gram726_run24Rows.map Grid.ofRows
private theorem box36647_15_gram726_run24_eq : (box36647_15_gram726_run16.bind (run row36647Orientation.signs 4 0x30a880a7a0838073)) = box36647_15_gram726_run24 := by decide +kernel

private theorem box36647_15_gram726_run : box36647_15_gram722_right.bind (run row36647Orientation.signs 28 0x30a880a7a0838073a372a072a75287427041a321327082a982a692764276317672a5a275a965a7657465a265426571657065956476526052) = box36647_15_gram726_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x30a880a7a0838073a372a072a75287427041a321327082a982a692764276317672a5a275a965a7657465a265426571657065956476526052 box36647_15_gram726_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x30a880a7a0838073a372a072a75287427041a321327082a982a692764276317672a5a275a965a765 box36647_15_gram726_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x30a880a7a0838073a372a072a75287427041a321327082a9 box36647_15_gram726_run16_eq (box36647_15_gram726_run24_eq)))

def box36647_15_gram726 : Tree 11 := .close 28 0x30a880a7a0838073a372a072a75287427041a321327082a982a692764276317672a5a275a965a7657465a265426571657065956476526052
private theorem box36647_15_gram726_checked : box36647_15_gram726.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram722_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram726_run (by decide +kernel)

def box36647_15_gram722 : Tree 11 := .split 7 0x82306194a9649154a46598649564 5 6 (188463954816610) box36647_15_gram723 box36647_15_gram726
private theorem box36647_15_gram722_checked : box36647_15_gram722.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram718_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram722_run box36647_15_gram722_left_eq box36647_15_gram722_right_eq box36647_15_gram723_checked box36647_15_gram726_checked

def box36647_15_gram718 : Tree 11 := .split 7 0xa0624051a2656594506260525041 4 6 (-164259653656738) box36647_15_gram719 box36647_15_gram722
private theorem box36647_15_gram718_checked : box36647_15_gram718.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram717_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram718_run box36647_15_gram718_left_eq box36647_15_gram718_right_eq box36647_15_gram719_checked box36647_15_gram722_checked

private def box36647_15_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram717_right.bind (run row36647Orientation.signs 8 0x9154a0624051427621a57465a26565949564506260525041))).map Grid.toRows)
private def box36647_15_gram727_run0 : Option (Grid 11) := box36647_15_gram727_run0Rows.map Grid.ofRows
private theorem box36647_15_gram727_run0_eq : (box36647_15_gram717_right.bind (run row36647Orientation.signs 8 0x9154a0624051427621a57465a26565949564506260525041)) = box36647_15_gram727_run0 := by decide +kernel

private def box36647_15_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram727_run0.bind (run row36647Orientation.signs 4 0x9154a06240514276))).map Grid.toRows)
private def box36647_15_gram727_run8 : Option (Grid 11) := box36647_15_gram727_run8Rows.map Grid.ofRows
private theorem box36647_15_gram727_run8_eq : (box36647_15_gram727_run0.bind (run row36647Orientation.signs 4 0x9154a06240514276)) = box36647_15_gram727_run8 := by decide +kernel

private theorem box36647_15_gram727_run : box36647_15_gram717_right.bind (run row36647Orientation.signs 12 0x9154a0624051427621a57465a26565949564506260525041) = box36647_15_gram727_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x9154a0624051427621a57465a26565949564506260525041 box36647_15_gram727_run0_eq (box36647_15_gram727_run8_eq)

private def box36647_15_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram727_run8 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram727_left : Option (Grid 11) := box36647_15_gram727_leftRows.map Grid.ofRows
private theorem box36647_15_gram727_left_eq : splitChild? row36647Orientation.signs box36647_15_gram727_run8 0 0 4 6 (-164259653656738) false = box36647_15_gram727_left := by decide +kernel

private def box36647_15_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram727_run8 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram727_right : Option (Grid 11) := box36647_15_gram727_rightRows.map Grid.ofRows
private theorem box36647_15_gram727_right_eq : splitChild? row36647Orientation.signs box36647_15_gram727_run8 0 0 4 6 (-164259653656738) true = box36647_15_gram727_right := by decide +kernel

private def box36647_15_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram727_left.bind (run row36647Orientation.signs 8 0x823085a99372a961905140516194a964925491545062a75260524251704185a682a62176a265716565946194986495648654))).map Grid.toRows)
private def box36647_15_gram728_run0 : Option (Grid 11) := box36647_15_gram728_run0Rows.map Grid.ofRows
private theorem box36647_15_gram728_run0_eq : (box36647_15_gram727_left.bind (run row36647Orientation.signs 8 0x823085a99372a961905140516194a964925491545062a75260524251704185a682a62176a265716565946194986495648654)) = box36647_15_gram728_run0 := by decide +kernel

private def box36647_15_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram728_run0.bind (run row36647Orientation.signs 8 0x823085a99372a961905140516194a964925491545062a75260524251704185a682a6))).map Grid.toRows)
private def box36647_15_gram728_run8 : Option (Grid 11) := box36647_15_gram728_run8Rows.map Grid.ofRows
private theorem box36647_15_gram728_run8_eq : (box36647_15_gram728_run0.bind (run row36647Orientation.signs 8 0x823085a99372a961905140516194a964925491545062a75260524251704185a682a6)) = box36647_15_gram728_run8 := by decide +kernel

private def box36647_15_gram728_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram728_run8.bind (run row36647Orientation.signs 8 0x823085a99372a961905140516194a9649254))).map Grid.toRows)
private def box36647_15_gram728_run16 : Option (Grid 11) := box36647_15_gram728_run16Rows.map Grid.ofRows
private theorem box36647_15_gram728_run16_eq : (box36647_15_gram728_run8.bind (run row36647Orientation.signs 8 0x823085a99372a961905140516194a9649254)) = box36647_15_gram728_run16 := by decide +kernel

private def box36647_15_gram728_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram728_run16.bind (run row36647Orientation.signs 1 0x8230))).map Grid.toRows)
private def box36647_15_gram728_run24 : Option (Grid 11) := box36647_15_gram728_run24Rows.map Grid.ofRows
private theorem box36647_15_gram728_run24_eq : (box36647_15_gram728_run16.bind (run row36647Orientation.signs 1 0x8230)) = box36647_15_gram728_run24 := by decide +kernel

private theorem box36647_15_gram728_run : box36647_15_gram727_left.bind (run row36647Orientation.signs 25 0x823085a99372a961905140516194a964925491545062a75260524251704185a682a62176a265716565946194986495648654) = box36647_15_gram728_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x823085a99372a961905140516194a964925491545062a75260524251704185a682a62176a265716565946194986495648654 box36647_15_gram728_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x823085a99372a961905140516194a964925491545062a75260524251704185a682a6 box36647_15_gram728_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x823085a99372a961905140516194a9649254 box36647_15_gram728_run16_eq (box36647_15_gram728_run24_eq)))

private def box36647_15_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram728_run24 0 0 5 6 (186129168964063) false).map Grid.toRows)
private def box36647_15_gram728_left : Option (Grid 11) := box36647_15_gram728_leftRows.map Grid.ofRows
private theorem box36647_15_gram728_left_eq : splitChild? row36647Orientation.signs box36647_15_gram728_run24 0 0 5 6 (186129168964063) false = box36647_15_gram728_left := by decide +kernel

private def box36647_15_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram728_run24 0 0 5 6 (186129168964063) true).map Grid.toRows)
private def box36647_15_gram728_right : Option (Grid 11) := box36647_15_gram728_rightRows.map Grid.ofRows
private theorem box36647_15_gram728_right_eq : splitChild? row36647Orientation.signs box36647_15_gram728_run24 0 0 5 6 (186129168964063) true = box36647_15_gram728_right := by decide +kernel

private def box36647_15_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram728_left.bind (run row36647Orientation.signs 8 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175a96492545062a7526052a32132703197429672a5a765a465a265716521656154))).map Grid.toRows)
private def box36647_15_gram729_run0 : Option (Grid 11) := box36647_15_gram729_run0Rows.map Grid.ofRows
private theorem box36647_15_gram729_run0_eq : (box36647_15_gram728_left.bind (run row36647Orientation.signs 8 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175a96492545062a7526052a32132703197429672a5a765a465a265716521656154)) = box36647_15_gram729_run0 := by decide +kernel

private def box36647_15_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram729_run0.bind (run row36647Orientation.signs 8 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175a96492545062a7526052a32132703197))).map Grid.toRows)
private def box36647_15_gram729_run8 : Option (Grid 11) := box36647_15_gram729_run8Rows.map Grid.ofRows
private theorem box36647_15_gram729_run8_eq : (box36647_15_gram729_run0.bind (run row36647Orientation.signs 8 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175a96492545062a7526052a32132703197)) = box36647_15_gram729_run8 := by decide +kernel

private def box36647_15_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram729_run8.bind (run row36647Orientation.signs 8 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175))).map Grid.toRows)
private def box36647_15_gram729_run16 : Option (Grid 11) := box36647_15_gram729_run16Rows.map Grid.ofRows
private theorem box36647_15_gram729_run16_eq : (box36647_15_gram729_run8.bind (run row36647Orientation.signs 8 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175)) = box36647_15_gram729_run16 := by decide +kernel

private def box36647_15_gram729_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram729_run16.bind (run row36647Orientation.signs 8 0x425121a0a083a072a34270414031327043a880959854a342a0619051))).map Grid.toRows)
private def box36647_15_gram729_run24 : Option (Grid 11) := box36647_15_gram729_run24Rows.map Grid.ofRows
private theorem box36647_15_gram729_run24_eq : (box36647_15_gram729_run16.bind (run row36647Orientation.signs 8 0x425121a0a083a072a34270414031327043a880959854a342a0619051)) = box36647_15_gram729_run24 := by decide +kernel

private def box36647_15_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram729_run24.bind (run row36647Orientation.signs 6 0x425121a0a083a072a3427041))).map Grid.toRows)
private def box36647_15_gram729_run32 : Option (Grid 11) := box36647_15_gram729_run32Rows.map Grid.ofRows
private theorem box36647_15_gram729_run32_eq : (box36647_15_gram729_run24.bind (run row36647Orientation.signs 6 0x425121a0a083a072a3427041)) = box36647_15_gram729_run32 := by decide +kernel

private theorem box36647_15_gram729_run : box36647_15_gram728_left.bind (run row36647Orientation.signs 38 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175a96492545062a7526052a32132703197429672a5a765a465a265716521656154) = box36647_15_gram729_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175a96492545062a7526052a32132703197429672a5a765a465a265716521656154 box36647_15_gram729_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175a96492545062a7526052a32132703197 box36647_15_gram729_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175 box36647_15_gram729_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x425121a0a083a072a34270414031327043a880959854a342a0619051 box36647_15_gram729_run24_eq (box36647_15_gram729_run32_eq))))

def box36647_15_gram729 : Tree 11 := .close 38 0x425121a0a083a072a34270414031327043a880959854a342a0619051704185a943a874964296927676a5a175a96492545062a7526052a32132703197429672a5a765a465a265716521656154
private theorem box36647_15_gram729_checked : box36647_15_gram729.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram728_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram729_run (by decide +kernel)

private def box36647_15_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram728_right.bind (run row36647Orientation.signs 8 0x30a880a770a67694a083a372a07280726072a7527652874232a17041a321327082a93197749676a572a58095a7657465a26571659564506260525061))).map Grid.toRows)
private def box36647_15_gram730_run0 : Option (Grid 11) := box36647_15_gram730_run0Rows.map Grid.ofRows
private theorem box36647_15_gram730_run0_eq : (box36647_15_gram728_right.bind (run row36647Orientation.signs 8 0x30a880a770a67694a083a372a07280726072a7527652874232a17041a321327082a93197749676a572a58095a7657465a26571659564506260525061)) = box36647_15_gram730_run0 := by decide +kernel

private def box36647_15_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram730_run0.bind (run row36647Orientation.signs 8 0x30a880a770a67694a083a372a07280726072a7527652874232a17041a321327082a93197749676a572a58095))).map Grid.toRows)
private def box36647_15_gram730_run8 : Option (Grid 11) := box36647_15_gram730_run8Rows.map Grid.ofRows
private theorem box36647_15_gram730_run8_eq : (box36647_15_gram730_run0.bind (run row36647Orientation.signs 8 0x30a880a770a67694a083a372a07280726072a7527652874232a17041a321327082a93197749676a572a58095)) = box36647_15_gram730_run8 := by decide +kernel

private def box36647_15_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram730_run8.bind (run row36647Orientation.signs 8 0x30a880a770a67694a083a372a07280726072a7527652874232a17041))).map Grid.toRows)
private def box36647_15_gram730_run16 : Option (Grid 11) := box36647_15_gram730_run16Rows.map Grid.ofRows
private theorem box36647_15_gram730_run16_eq : (box36647_15_gram730_run8.bind (run row36647Orientation.signs 8 0x30a880a770a67694a083a372a07280726072a7527652874232a17041)) = box36647_15_gram730_run16 := by decide +kernel

private def box36647_15_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram730_run16.bind (run row36647Orientation.signs 6 0x30a880a770a67694a083a372))).map Grid.toRows)
private def box36647_15_gram730_run24 : Option (Grid 11) := box36647_15_gram730_run24Rows.map Grid.ofRows
private theorem box36647_15_gram730_run24_eq : (box36647_15_gram730_run16.bind (run row36647Orientation.signs 6 0x30a880a770a67694a083a372)) = box36647_15_gram730_run24 := by decide +kernel

private theorem box36647_15_gram730_run : box36647_15_gram728_right.bind (run row36647Orientation.signs 30 0x30a880a770a67694a083a372a07280726072a7527652874232a17041a321327082a93197749676a572a58095a7657465a26571659564506260525061) = box36647_15_gram730_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x30a880a770a67694a083a372a07280726072a7527652874232a17041a321327082a93197749676a572a58095a7657465a26571659564506260525061 box36647_15_gram730_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x30a880a770a67694a083a372a07280726072a7527652874232a17041a321327082a93197749676a572a58095 box36647_15_gram730_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x30a880a770a67694a083a372a07280726072a7527652874232a17041 box36647_15_gram730_run16_eq (box36647_15_gram730_run24_eq)))

def box36647_15_gram730 : Tree 11 := .close 30 0x30a880a770a67694a083a372a07280726072a7527652874232a17041a321327082a93197749676a572a58095a7657465a26571659564506260525061
private theorem box36647_15_gram730_checked : box36647_15_gram730.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram728_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram730_run (by decide +kernel)

def box36647_15_gram728 : Tree 11 := .split 25 0x823085a99372a961905140516194a964925491545062a75260524251704185a682a62176a265716565946194986495648654 5 6 (186129168964063) box36647_15_gram729 box36647_15_gram730
private theorem box36647_15_gram728_checked : box36647_15_gram728.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram727_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram728_run box36647_15_gram728_left_eq box36647_15_gram728_right_eq box36647_15_gram729_checked box36647_15_gram730_checked

private def box36647_15_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram727_right.bind (run row36647Orientation.signs 8 0x6194a964915442512176a465619498649564))).map Grid.toRows)
private def box36647_15_gram731_run0 : Option (Grid 11) := box36647_15_gram731_run0Rows.map Grid.ofRows
private theorem box36647_15_gram731_run0_eq : (box36647_15_gram727_right.bind (run row36647Orientation.signs 8 0x6194a964915442512176a465619498649564)) = box36647_15_gram731_run0 := by decide +kernel

private def box36647_15_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram731_run0.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_15_gram731_run8 : Option (Grid 11) := box36647_15_gram731_run8Rows.map Grid.ofRows
private theorem box36647_15_gram731_run8_eq : (box36647_15_gram731_run0.bind (run row36647Orientation.signs 1 0x6194)) = box36647_15_gram731_run8 := by decide +kernel

private theorem box36647_15_gram731_run : box36647_15_gram727_right.bind (run row36647Orientation.signs 9 0x6194a964915442512176a465619498649564) = box36647_15_gram731_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6194a964915442512176a465619498649564 box36647_15_gram731_run0_eq (box36647_15_gram731_run8_eq)

private def box36647_15_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram731_run8 0 0 5 6 (187935640282403) false).map Grid.toRows)
private def box36647_15_gram731_left : Option (Grid 11) := box36647_15_gram731_leftRows.map Grid.ofRows
private theorem box36647_15_gram731_left_eq : splitChild? row36647Orientation.signs box36647_15_gram731_run8 0 0 5 6 (187935640282403) false = box36647_15_gram731_left := by decide +kernel

private def box36647_15_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram731_run8 0 0 5 6 (187935640282403) true).map Grid.toRows)
private def box36647_15_gram731_right : Option (Grid 11) := box36647_15_gram731_rightRows.map Grid.ofRows
private theorem box36647_15_gram731_right_eq : splitChild? row36647Orientation.signs box36647_15_gram731_run8 0 0 5 6 (187935640282403) true = box36647_15_gram731_right := by decide +kernel

private def box36647_15_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram731_left.bind (run row36647Orientation.signs 8 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a96190515021327082a776a52154a752a45261528742704182a982a6a765a465a265426571652165))).map Grid.toRows)
private def box36647_15_gram732_run0 : Option (Grid 11) := box36647_15_gram732_run0Rows.map Grid.ofRows
private theorem box36647_15_gram732_run0_eq : (box36647_15_gram731_left.bind (run row36647Orientation.signs 8 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a96190515021327082a776a52154a752a45261528742704182a982a6a765a465a265426571652165)) = box36647_15_gram732_run0 := by decide +kernel

private def box36647_15_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram732_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a96190515021327082a776a52154a752a452615287427041))).map Grid.toRows)
private def box36647_15_gram732_run8 : Option (Grid 11) := box36647_15_gram732_run8Rows.map Grid.ofRows
private theorem box36647_15_gram732_run8_eq : (box36647_15_gram732_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a96190515021327082a776a52154a752a452615287427041)) = box36647_15_gram732_run8 := by decide +kernel

private def box36647_15_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram732_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a961905150213270))).map Grid.toRows)
private def box36647_15_gram732_run16 : Option (Grid 11) := box36647_15_gram732_run16Rows.map Grid.ofRows
private theorem box36647_15_gram732_run16_eq : (box36647_15_gram732_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a961905150213270)) = box36647_15_gram732_run16 := by decide +kernel

private def box36647_15_gram732_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram732_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230321082a98095985432a1a961a32185a93176a1757165))).map Grid.toRows)
private def box36647_15_gram732_run24 : Option (Grid 11) := box36647_15_gram732_run24Rows.map Grid.ofRows
private theorem box36647_15_gram732_run24_eq : (box36647_15_gram732_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230321082a98095985432a1a961a32185a93176a1757165)) = box36647_15_gram732_run24 := by decide +kernel

private def box36647_15_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram732_run24.bind (run row36647Orientation.signs 6 0x84a2a4828230321082a98095))).map Grid.toRows)
private def box36647_15_gram732_run32 : Option (Grid 11) := box36647_15_gram732_run32Rows.map Grid.ofRows
private theorem box36647_15_gram732_run32_eq : (box36647_15_gram732_run24.bind (run row36647Orientation.signs 6 0x84a2a4828230321082a98095)) = box36647_15_gram732_run32 := by decide +kernel

private theorem box36647_15_gram732_run : box36647_15_gram731_left.bind (run row36647Orientation.signs 38 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a96190515021327082a776a52154a752a45261528742704182a982a6a765a465a265426571652165) = box36647_15_gram732_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a96190515021327082a776a52154a752a45261528742704182a982a6a765a465a265426571652165 box36647_15_gram732_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a96190515021327082a776a52154a752a452615287427041 box36647_15_gram732_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a961905150213270 box36647_15_gram732_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x84a2a4828230321082a98095985432a1a961a32185a93176a1757165 box36647_15_gram732_run24_eq (box36647_15_gram732_run32_eq))))

def box36647_15_gram732 : Tree 11 := .close 38 0x84a2a4828230321082a98095985432a1a961a32185a93176a17571659854637261528542a96190515021327082a776a52154a752a45261528742704182a982a6a765a465a265426571652165
private theorem box36647_15_gram732_checked : box36647_15_gram732.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram731_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram732_run (by decide +kernel)

private def box36647_15_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram731_right.bind (run row36647Orientation.signs 8 0x721070a880a78076a0838073a372a0726072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716595648654))).map Grid.toRows)
private def box36647_15_gram733_run0 : Option (Grid 11) := box36647_15_gram733_run0Rows.map Grid.ofRows
private theorem box36647_15_gram733_run0_eq : (box36647_15_gram731_right.bind (run row36647Orientation.signs 8 0x721070a880a78076a0838073a372a0726072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716595648654)) = box36647_15_gram733_run0 := by decide +kernel

private def box36647_15_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram733_run0.bind (run row36647Orientation.signs 8 0x721070a880a78076a0838073a372a0726072a752874232a17041a321327082a9319782a67496))).map Grid.toRows)
private def box36647_15_gram733_run8 : Option (Grid 11) := box36647_15_gram733_run8Rows.map Grid.ofRows
private theorem box36647_15_gram733_run8_eq : (box36647_15_gram733_run0.bind (run row36647Orientation.signs 8 0x721070a880a78076a0838073a372a0726072a752874232a17041a321327082a9319782a67496)) = box36647_15_gram733_run8 := by decide +kernel

private def box36647_15_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram733_run8.bind (run row36647Orientation.signs 8 0x721070a880a78076a0838073a372a0726072a7528742))).map Grid.toRows)
private def box36647_15_gram733_run16 : Option (Grid 11) := box36647_15_gram733_run16Rows.map Grid.ofRows
private theorem box36647_15_gram733_run16_eq : (box36647_15_gram733_run8.bind (run row36647Orientation.signs 8 0x721070a880a78076a0838073a372a0726072a7528742)) = box36647_15_gram733_run16 := by decide +kernel

private def box36647_15_gram733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram733_run16.bind (run row36647Orientation.signs 3 0x721070a880a7))).map Grid.toRows)
private def box36647_15_gram733_run24 : Option (Grid 11) := box36647_15_gram733_run24Rows.map Grid.ofRows
private theorem box36647_15_gram733_run24_eq : (box36647_15_gram733_run16.bind (run row36647Orientation.signs 3 0x721070a880a7)) = box36647_15_gram733_run24 := by decide +kernel

private theorem box36647_15_gram733_run : box36647_15_gram731_right.bind (run row36647Orientation.signs 27 0x721070a880a78076a0838073a372a0726072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716595648654) = box36647_15_gram733_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x721070a880a78076a0838073a372a0726072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716595648654 box36647_15_gram733_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x721070a880a78076a0838073a372a0726072a752874232a17041a321327082a9319782a67496 box36647_15_gram733_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x721070a880a78076a0838073a372a0726072a7528742 box36647_15_gram733_run16_eq (box36647_15_gram733_run24_eq)))

def box36647_15_gram733 : Tree 11 := .close 27 0x721070a880a78076a0838073a372a0726072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716595648654
private theorem box36647_15_gram733_checked : box36647_15_gram733.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram731_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram733_run (by decide +kernel)

def box36647_15_gram731 : Tree 11 := .split 9 0x6194a964915442512176a465619498649564 5 6 (187935640282403) box36647_15_gram732 box36647_15_gram733
private theorem box36647_15_gram731_checked : box36647_15_gram731.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram727_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram731_run box36647_15_gram731_left_eq box36647_15_gram731_right_eq box36647_15_gram732_checked box36647_15_gram733_checked

def box36647_15_gram727 : Tree 11 := .split 12 0x9154a0624051427621a57465a26565949564506260525041 4 6 (-164259653656738) box36647_15_gram728 box36647_15_gram731
private theorem box36647_15_gram727_checked : box36647_15_gram727.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram717_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram727_run box36647_15_gram727_left_eq box36647_15_gram727_right_eq box36647_15_gram728_checked box36647_15_gram731_checked

def box36647_15_gram717 : Tree 11 := .split 3 0x749674657652 4 5 (16915968338578) box36647_15_gram718 box36647_15_gram727
theorem box36647_15_gram717_checked : box36647_15_gram717.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram685_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram717_run box36647_15_gram717_left_eq box36647_15_gram717_right_eq box36647_15_gram718_checked box36647_15_gram727_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
