module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram977_left.bind (run row17503Orientation.signs 6 0x9031938191a882a5a28587a1))).map Grid.toRows)
private def box17503_12_gram978_run0 : Option (Grid 11) := box17503_12_gram978_run0Rows.map Grid.ofRows
private theorem box17503_12_gram978_run0_eq : (box17503_12_gram977_left.bind (run row17503Orientation.signs 6 0x9031938191a882a5a28587a1)) = box17503_12_gram978_run0 := by decide +kernel

private theorem box17503_12_gram978_run : box17503_12_gram977_left.bind (run row17503Orientation.signs 6 0x9031938191a882a5a28587a1) = box17503_12_gram978_run0 :=
  box17503_12_gram978_run0_eq

private def box17503_12_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram978_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram978_left : Option (Grid 11) := box17503_12_gram978_leftRows.map Grid.ofRows
private theorem box17503_12_gram978_left_eq : splitChild? row17503Orientation.signs box17503_12_gram978_run0 0 0 1 8 (175674654394200) false = box17503_12_gram978_left := by decide +kernel

private def box17503_12_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram978_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram978_right : Option (Grid 11) := box17503_12_gram978_rightRows.map Grid.ofRows
private theorem box17503_12_gram978_right_eq : splitChild? row17503Orientation.signs box17503_12_gram978_run0 0 0 1 8 (175674654394200) true = box17503_12_gram978_right := by decide +kernel

private def box17503_12_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram978_left.bind (run row17503Orientation.signs 4 0x438184a1a0818031))).map Grid.toRows)
private def box17503_12_gram979_run0 : Option (Grid 11) := box17503_12_gram979_run0Rows.map Grid.ofRows
private theorem box17503_12_gram979_run0_eq : (box17503_12_gram978_left.bind (run row17503Orientation.signs 4 0x438184a1a0818031)) = box17503_12_gram979_run0 := by decide +kernel

private theorem box17503_12_gram979_run : box17503_12_gram978_left.bind (run row17503Orientation.signs 4 0x438184a1a0818031) = box17503_12_gram979_run0 :=
  box17503_12_gram979_run0_eq

private def box17503_12_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram979_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram979_left : Option (Grid 11) := box17503_12_gram979_leftRows.map Grid.ofRows
private theorem box17503_12_gram979_left_eq : splitChild? row17503Orientation.signs box17503_12_gram979_run0 0 0 1 10 (112815980040712) false = box17503_12_gram979_left := by decide +kernel

private def box17503_12_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram979_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram979_right : Option (Grid 11) := box17503_12_gram979_rightRows.map Grid.ofRows
private theorem box17503_12_gram979_right_eq : splitChild? row17503Orientation.signs box17503_12_gram979_run0 0 0 1 10 (112815980040712) true = box17503_12_gram979_right := by decide +kernel

private theorem box17503_12_gram980_run : box17503_12_gram979_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram979_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram979_left

private def box17503_12_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram979_left 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram980_left : Option (Grid 11) := box17503_12_gram980_leftRows.map Grid.ofRows
private theorem box17503_12_gram980_left_eq : splitChild? row17503Orientation.signs box17503_12_gram979_left 0 0 8 10 (-137670265682879) false = box17503_12_gram980_left := by decide +kernel

private def box17503_12_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram979_left 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram980_right : Option (Grid 11) := box17503_12_gram980_rightRows.map Grid.ofRows
private theorem box17503_12_gram980_right_eq : splitChild? row17503Orientation.signs box17503_12_gram979_left 0 0 8 10 (-137670265682879) true = box17503_12_gram980_right := by decide +kernel

private def box17503_12_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram980_left.bind (run row17503Orientation.signs 8 0x6194a041403164a954a1a94153a891a851a8a28587a1a381))).map Grid.toRows)
private def box17503_12_gram981_run0 : Option (Grid 11) := box17503_12_gram981_run0Rows.map Grid.ofRows
private theorem box17503_12_gram981_run0_eq : (box17503_12_gram980_left.bind (run row17503Orientation.signs 8 0x6194a041403164a954a1a94153a891a851a8a28587a1a381)) = box17503_12_gram981_run0 := by decide +kernel

private def box17503_12_gram981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram981_run0.bind (run row17503Orientation.signs 4 0x6194a041403164a9))).map Grid.toRows)
private def box17503_12_gram981_run8 : Option (Grid 11) := box17503_12_gram981_run8Rows.map Grid.ofRows
private theorem box17503_12_gram981_run8_eq : (box17503_12_gram981_run0.bind (run row17503Orientation.signs 4 0x6194a041403164a9)) = box17503_12_gram981_run8 := by decide +kernel

private theorem box17503_12_gram981_run : box17503_12_gram980_left.bind (run row17503Orientation.signs 12 0x6194a041403164a954a1a94153a891a851a8a28587a1a381) = box17503_12_gram981_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x6194a041403164a954a1a94153a891a851a8a28587a1a381 box17503_12_gram981_run0_eq (box17503_12_gram981_run8_eq)

private def box17503_12_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram981_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram981_left : Option (Grid 11) := box17503_12_gram981_leftRows.map Grid.ofRows
private theorem box17503_12_gram981_left_eq : splitChild? row17503Orientation.signs box17503_12_gram981_run8 0 0 1 8 (163608991697155) false = box17503_12_gram981_left := by decide +kernel

private def box17503_12_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram981_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram981_right : Option (Grid 11) := box17503_12_gram981_rightRows.map Grid.ofRows
private theorem box17503_12_gram981_right_eq : splitChild? row17503Orientation.signs box17503_12_gram981_run8 0 0 1 8 (163608991697155) true = box17503_12_gram981_right := by decide +kernel

private def box17503_12_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram981_left.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a041403151989543504397a154a1438153a851a8519895a3718384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram982_run0 : Option (Grid 11) := box17503_12_gram982_run0Rows.map Grid.ofRows
private theorem box17503_12_gram982_run0_eq : (box17503_12_gram981_left.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a041403151989543504397a154a1438153a851a8519895a3718384a1a3819381a0818031)) = box17503_12_gram982_run0 := by decide +kernel

private def box17503_12_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram982_run0.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a041403151989543504397a154a1438153a851a8))).map Grid.toRows)
private def box17503_12_gram982_run8 : Option (Grid 11) := box17503_12_gram982_run8Rows.map Grid.ofRows
private theorem box17503_12_gram982_run8_eq : (box17503_12_gram982_run0.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a041403151989543504397a154a1438153a851a8)) = box17503_12_gram982_run8 := by decide +kernel

private def box17503_12_gram982_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram982_run8.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a0414031))).map Grid.toRows)
private def box17503_12_gram982_run16 : Option (Grid 11) := box17503_12_gram982_run16Rows.map Grid.ofRows
private theorem box17503_12_gram982_run16_eq : (box17503_12_gram982_run8.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a0414031)) = box17503_12_gram982_run16 := by decide +kernel

private def box17503_12_gram982_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram982_run16.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a1))).map Grid.toRows)
private def box17503_12_gram982_run24 : Option (Grid 11) := box17503_12_gram982_run24Rows.map Grid.ofRows
private theorem box17503_12_gram982_run24_eq : (box17503_12_gram982_run16.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a1)) = box17503_12_gram982_run24 := by decide +kernel

private def box17503_12_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram982_run24.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a2102176619460526571648063806120619460528671657164806194867164806120605286716571725161206052))).map Grid.toRows)
private def box17503_12_gram982_run32 : Option (Grid 11) := box17503_12_gram982_run32Rows.map Grid.ofRows
private theorem box17503_12_gram982_run32_eq : (box17503_12_gram982_run24.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a2102176619460526571648063806120619460528671657164806194867164806120605286716571725161206052)) = box17503_12_gram982_run32 := by decide +kernel

private def box17503_12_gram982_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram982_run32.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a21021766194605265716480638061206194605286716571648061948671))).map Grid.toRows)
private def box17503_12_gram982_run40 : Option (Grid 11) := box17503_12_gram982_run40Rows.map Grid.ofRows
private theorem box17503_12_gram982_run40_eq : (box17503_12_gram982_run32.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a21021766194605265716480638061206194605286716571648061948671)) = box17503_12_gram982_run40 := by decide +kernel

private def box17503_12_gram982_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram982_run40.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380))).map Grid.toRows)
private def box17503_12_gram982_run48 : Option (Grid 11) := box17503_12_gram982_run48Rows.map Grid.ofRows
private theorem box17503_12_gram982_run48_eq : (box17503_12_gram982_run40.bind (run row17503Orientation.signs 8 0x715275a1726121a061305120a210217661946052657164806380)) = box17503_12_gram982_run48 := by decide +kernel

private def box17503_12_gram982_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram982_run48.bind (run row17503Orientation.signs 5 0x715275a1726121a06130))).map Grid.toRows)
private def box17503_12_gram982_run56 : Option (Grid 11) := box17503_12_gram982_run56Rows.map Grid.ofRows
private theorem box17503_12_gram982_run56_eq : (box17503_12_gram982_run48.bind (run row17503Orientation.signs 5 0x715275a1726121a06130)) = box17503_12_gram982_run56 := by decide +kernel

private theorem box17503_12_gram982_run : box17503_12_gram981_left.bind (run row17503Orientation.signs 61 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a041403151989543504397a154a1438153a851a8519895a3718384a1a3819381a0818031) = box17503_12_gram982_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a041403151989543504397a154a1438153a851a8519895a3718384a1a3819381a0818031 box17503_12_gram982_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a041403151989543504397a154a1438153a851a8 box17503_12_gram982_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a0414031 box17503_12_gram982_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a1 box17503_12_gram982_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x715275a1726121a061305120a2102176619460526571648063806120619460528671657164806194867164806120605286716571725161206052 box17503_12_gram982_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x715275a1726121a061305120a21021766194605265716480638061206194605286716571648061948671 box17503_12_gram982_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x715275a1726121a061305120a210217661946052657164806380 box17503_12_gram982_run48_eq (box17503_12_gram982_run56_eq)))))))

def box17503_12_gram982 : Tree 11 := .close 61 0x715275a1726121a061305120a210217661946052657164806380612061946052867165716480619486716480612060528671657172516120605275a16571519875a195a87296954354a192a121a050a85198954354a1a041403151989543504397a154a1438153a851a8519895a3718384a1a3819381a0818031
private theorem box17503_12_gram982_checked : box17503_12_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram981_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram982_run (by decide +kernel)

private def box17503_12_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram981_right.bind (run row17503Orientation.signs 8 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0a21091a851a8519895a354a3718387a184a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_12_gram983_run0 : Option (Grid 11) := box17503_12_gram983_run0Rows.map Grid.ofRows
private theorem box17503_12_gram983_run0_eq : (box17503_12_gram981_right.bind (run row17503Orientation.signs 8 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0a21091a851a8519895a354a3718387a184a140a1a38193814381a08184318031)) = box17503_12_gram983_run0 := by decide +kernel

private def box17503_12_gram983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram983_run0.bind (run row17503Orientation.signs 8 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0a21091a851a8519895a354a3718387a1))).map Grid.toRows)
private def box17503_12_gram983_run8 : Option (Grid 11) := box17503_12_gram983_run8Rows.map Grid.ofRows
private theorem box17503_12_gram983_run8_eq : (box17503_12_gram983_run0.bind (run row17503Orientation.signs 8 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0a21091a851a8519895a354a3718387a1)) = box17503_12_gram983_run8 := by decide +kernel

private def box17503_12_gram983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram983_run8.bind (run row17503Orientation.signs 8 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0))).map Grid.toRows)
private def box17503_12_gram983_run16 : Option (Grid 11) := box17503_12_gram983_run16Rows.map Grid.ofRows
private theorem box17503_12_gram983_run16_eq : (box17503_12_gram983_run8.bind (run row17503Orientation.signs 8 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0)) = box17503_12_gram983_run16 := by decide +kernel

private def box17503_12_gram983_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram983_run16.bind (run row17503Orientation.signs 8 0x4296927692a1a251725142802130321064a9))).map Grid.toRows)
private def box17503_12_gram983_run24 : Option (Grid 11) := box17503_12_gram983_run24Rows.map Grid.ofRows
private theorem box17503_12_gram983_run24_eq : (box17503_12_gram983_run16.bind (run row17503Orientation.signs 8 0x4296927692a1a251725142802130321064a9)) = box17503_12_gram983_run24 := by decide +kernel

private def box17503_12_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram983_run24.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_12_gram983_run32 : Option (Grid 11) := box17503_12_gram983_run32Rows.map Grid.ofRows
private theorem box17503_12_gram983_run32_eq : (box17503_12_gram983_run24.bind (run row17503Orientation.signs 1 0x4296)) = box17503_12_gram983_run32 := by decide +kernel

private theorem box17503_12_gram983_run : box17503_12_gram981_right.bind (run row17503Orientation.signs 33 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0a21091a851a8519895a354a3718387a184a140a1a38193814381a08184318031) = box17503_12_gram983_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0a21091a851a8519895a354a3718387a184a140a1a38193814381a08184318031 box17503_12_gram983_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0a21091a851a8519895a354a3718387a1 box17503_12_gram983_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0 box17503_12_gram983_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927692a1a251725142802130321064a9 box17503_12_gram983_run24_eq (box17503_12_gram983_run32_eq))))

def box17503_12_gram983 : Tree 11 := .close 33 0x4296927692a1a251725142802130321064a932a882a597a175a14251a941403121a0a21091a851a8519895a354a3718387a184a140a1a38193814381a08184318031
private theorem box17503_12_gram983_checked : box17503_12_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram981_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram983_run (by decide +kernel)

def box17503_12_gram981 : Tree 11 := .split 12 0x6194a041403164a954a1a94153a891a851a8a28587a1a381 1 8 (163608991697155) box17503_12_gram982 box17503_12_gram983
private theorem box17503_12_gram981_checked : box17503_12_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram980_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram981_run box17503_12_gram981_left_eq box17503_12_gram981_right_eq box17503_12_gram982_checked box17503_12_gram983_checked

private def box17503_12_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram980_right.bind (run row17503Orientation.signs 2 0x90a1a941))).map Grid.toRows)
private def box17503_12_gram984_run0 : Option (Grid 11) := box17503_12_gram984_run0Rows.map Grid.ofRows
private theorem box17503_12_gram984_run0_eq : (box17503_12_gram980_right.bind (run row17503Orientation.signs 2 0x90a1a941)) = box17503_12_gram984_run0 := by decide +kernel

private theorem box17503_12_gram984_run : box17503_12_gram980_right.bind (run row17503Orientation.signs 2 0x90a1a941) = box17503_12_gram984_run0 :=
  box17503_12_gram984_run0_eq

private def box17503_12_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram984_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram984_left : Option (Grid 11) := box17503_12_gram984_leftRows.map Grid.ofRows
private theorem box17503_12_gram984_left_eq : splitChild? row17503Orientation.signs box17503_12_gram984_run0 0 0 1 8 (163608991697155) false = box17503_12_gram984_left := by decide +kernel

private def box17503_12_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram984_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram984_right : Option (Grid 11) := box17503_12_gram984_rightRows.map Grid.ofRows
private theorem box17503_12_gram984_right_eq : splitChild? row17503Orientation.signs box17503_12_gram984_run0 0 0 1 8 (163608991697155) true = box17503_12_gram984_right := by decide +kernel

private def box17503_12_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram984_left.bind (run row17503Orientation.signs 8 0xa25151a85198954354a15198954354a14381a03153a851a8718384a1a381938190818031))).map Grid.toRows)
private def box17503_12_gram985_run0 : Option (Grid 11) := box17503_12_gram985_run0Rows.map Grid.ofRows
private theorem box17503_12_gram985_run0_eq : (box17503_12_gram984_left.bind (run row17503Orientation.signs 8 0xa25151a85198954354a15198954354a14381a03153a851a8718384a1a381938190818031)) = box17503_12_gram985_run0 := by decide +kernel

private def box17503_12_gram985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram985_run0.bind (run row17503Orientation.signs 8 0xa25151a85198954354a15198954354a14381a031))).map Grid.toRows)
private def box17503_12_gram985_run8 : Option (Grid 11) := box17503_12_gram985_run8Rows.map Grid.ofRows
private theorem box17503_12_gram985_run8_eq : (box17503_12_gram985_run0.bind (run row17503Orientation.signs 8 0xa25151a85198954354a15198954354a14381a031)) = box17503_12_gram985_run8 := by decide +kernel

private def box17503_12_gram985_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram985_run8.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_12_gram985_run16 : Option (Grid 11) := box17503_12_gram985_run16Rows.map Grid.ofRows
private theorem box17503_12_gram985_run16_eq : (box17503_12_gram985_run8.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_12_gram985_run16 := by decide +kernel

private theorem box17503_12_gram985_run : box17503_12_gram984_left.bind (run row17503Orientation.signs 18 0xa25151a85198954354a15198954354a14381a03153a851a8718384a1a381938190818031) = box17503_12_gram985_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25151a85198954354a15198954354a14381a03153a851a8718384a1a381938190818031 box17503_12_gram985_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25151a85198954354a15198954354a14381a031 box17503_12_gram985_run8_eq (box17503_12_gram985_run16_eq))

private def box17503_12_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram985_run16 0 0 8 10 (-131456694272338) false).map Grid.toRows)
private def box17503_12_gram985_left : Option (Grid 11) := box17503_12_gram985_leftRows.map Grid.ofRows
private theorem box17503_12_gram985_left_eq : splitChild? row17503Orientation.signs box17503_12_gram985_run16 0 0 8 10 (-131456694272338) false = box17503_12_gram985_left := by decide +kernel

private def box17503_12_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram985_run16 0 0 8 10 (-131456694272338) true).map Grid.toRows)
private def box17503_12_gram985_right : Option (Grid 11) := box17503_12_gram985_rightRows.map Grid.ofRows
private theorem box17503_12_gram985_right_eq : splitChild? row17503Orientation.signs box17503_12_gram985_run16 0 0 8 10 (-131456694272338) true = box17503_12_gram985_right := by decide +kernel

private def box17503_12_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram985_left.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a154a193814381a251a941a03121a053a891a851a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram986_run0 : Option (Grid 11) := box17503_12_gram986_run0Rows.map Grid.ofRows
private theorem box17503_12_gram986_run0_eq : (box17503_12_gram985_left.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a154a193814381a251a941a03121a053a891a851a8718387a184a140a1a381a081)) = box17503_12_gram986_run0 := by decide +kernel

private def box17503_12_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram986_run0.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a154a193814381a251a941a03121a053a8))).map Grid.toRows)
private def box17503_12_gram986_run8 : Option (Grid 11) := box17503_12_gram986_run8Rows.map Grid.ofRows
private theorem box17503_12_gram986_run8_eq : (box17503_12_gram986_run0.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a154a193814381a251a941a03121a053a8)) = box17503_12_gram986_run8 := by decide +kernel

private def box17503_12_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram986_run8.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a1))).map Grid.toRows)
private def box17503_12_gram986_run16 : Option (Grid 11) := box17503_12_gram986_run16Rows.map Grid.ofRows
private theorem box17503_12_gram986_run16_eq : (box17503_12_gram986_run8.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a1)) = box17503_12_gram986_run16 := by decide +kernel

private def box17503_12_gram986_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram986_run16.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a2517251))).map Grid.toRows)
private def box17503_12_gram986_run24 : Option (Grid 11) := box17503_12_gram986_run24Rows.map Grid.ofRows
private theorem box17503_12_gram986_run24_eq : (box17503_12_gram986_run16.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a2517251)) = box17503_12_gram986_run24 := by decide +kernel

private def box17503_12_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram986_run24.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296))).map Grid.toRows)
private def box17503_12_gram986_run32 : Option (Grid 11) := box17503_12_gram986_run32Rows.map Grid.ofRows
private theorem box17503_12_gram986_run32_eq : (box17503_12_gram986_run24.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296)) = box17503_12_gram986_run32 := by decide +kernel

private def box17503_12_gram986_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram986_run32.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a03210429692769243))).map Grid.toRows)
private def box17503_12_gram986_run40 : Option (Grid 11) := box17503_12_gram986_run40Rows.map Grid.ofRows
private theorem box17503_12_gram986_run40_eq : (box17503_12_gram986_run32.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a03210429692769243)) = box17503_12_gram986_run40 := by decide +kernel

private def box17503_12_gram986_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram986_run40.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a2853294))).map Grid.toRows)
private def box17503_12_gram986_run48 : Option (Grid 11) := box17503_12_gram986_run48Rows.map Grid.ofRows
private theorem box17503_12_gram986_run48_eq : (box17503_12_gram986_run40.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a2853294)) = box17503_12_gram986_run48 := by decide +kernel

private def box17503_12_gram986_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram986_run48.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a25172513251))).map Grid.toRows)
private def box17503_12_gram986_run56 : Option (Grid 11) := box17503_12_gram986_run56Rows.map Grid.ofRows
private theorem box17503_12_gram986_run56_eq : (box17503_12_gram986_run48.bind (run row17503Orientation.signs 8 0x426364534253659263924392637292a142a1a25172513251)) = box17503_12_gram986_run56 := by decide +kernel

private def box17503_12_gram986_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram986_run56.bind (run row17503Orientation.signs 4 0x4263645342536592))).map Grid.toRows)
private def box17503_12_gram986_run64 : Option (Grid 11) := box17503_12_gram986_run64Rows.map Grid.ofRows
private theorem box17503_12_gram986_run64_eq : (box17503_12_gram986_run56.bind (run row17503Orientation.signs 4 0x4263645342536592)) = box17503_12_gram986_run64 := by decide +kernel

private theorem box17503_12_gram986_run : box17503_12_gram985_left.bind (run row17503Orientation.signs 68 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a154a193814381a251a941a03121a053a891a851a8718387a184a140a1a381a081) = box17503_12_gram986_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a154a193814381a251a941a03121a053a891a851a8718387a184a140a1a381a081 box17503_12_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a154a193814381a251a941a03121a053a8 box17503_12_gram986_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a1 box17503_12_gram986_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a2517251 box17503_12_gram986_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296 box17503_12_gram986_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a03210429692769243 box17503_12_gram986_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a2853294 box17503_12_gram986_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x426364534253659263924392637292a142a1a25172513251 box17503_12_gram986_run56_eq (box17503_12_gram986_run64_eq))))))))

def box17503_12_gram986 : Tree 11 := .close 68 0x426364534253659263924392637292a142a1a2517251325121305120321021a972969276a285329492438243725121a0321042969276924397a175a1a251725121a0428032104296927682a571834253504392a1a25172514251403121a0321064a987a597a175a154a193814381a251a941a03121a053a891a851a8718387a184a140a1a381a081
private theorem box17503_12_gram986_checked : box17503_12_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram985_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram986_run (by decide +kernel)

private def box17503_12_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram985_right.bind (run row17503Orientation.signs 8 0x105353925092958292a1a25182312130321021a99276a28597a17251325182a021a07183954375a154a1a251a94121a053a891a851a850a887a3a381a081))).map Grid.toRows)
private def box17503_12_gram987_run0 : Option (Grid 11) := box17503_12_gram987_run0Rows.map Grid.ofRows
private theorem box17503_12_gram987_run0_eq : (box17503_12_gram985_right.bind (run row17503Orientation.signs 8 0x105353925092958292a1a25182312130321021a99276a28597a17251325182a021a07183954375a154a1a251a94121a053a891a851a850a887a3a381a081)) = box17503_12_gram987_run0 := by decide +kernel

private def box17503_12_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram987_run0.bind (run row17503Orientation.signs 8 0x105353925092958292a1a25182312130321021a99276a28597a17251325182a021a07183954375a154a1a251a941))).map Grid.toRows)
private def box17503_12_gram987_run8 : Option (Grid 11) := box17503_12_gram987_run8Rows.map Grid.ofRows
private theorem box17503_12_gram987_run8_eq : (box17503_12_gram987_run0.bind (run row17503Orientation.signs 8 0x105353925092958292a1a25182312130321021a99276a28597a17251325182a021a07183954375a154a1a251a941)) = box17503_12_gram987_run8 := by decide +kernel

private def box17503_12_gram987_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram987_run8.bind (run row17503Orientation.signs 8 0x105353925092958292a1a25182312130321021a99276a28597a172513251))).map Grid.toRows)
private def box17503_12_gram987_run16 : Option (Grid 11) := box17503_12_gram987_run16Rows.map Grid.ofRows
private theorem box17503_12_gram987_run16_eq : (box17503_12_gram987_run8.bind (run row17503Orientation.signs 8 0x105353925092958292a1a25182312130321021a99276a28597a172513251)) = box17503_12_gram987_run16 := by decide +kernel

private def box17503_12_gram987_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram987_run16.bind (run row17503Orientation.signs 7 0x105353925092958292a1a2518231))).map Grid.toRows)
private def box17503_12_gram987_run24 : Option (Grid 11) := box17503_12_gram987_run24Rows.map Grid.ofRows
private theorem box17503_12_gram987_run24_eq : (box17503_12_gram987_run16.bind (run row17503Orientation.signs 7 0x105353925092958292a1a2518231)) = box17503_12_gram987_run24 := by decide +kernel

private theorem box17503_12_gram987_run : box17503_12_gram985_right.bind (run row17503Orientation.signs 31 0x105353925092958292a1a25182312130321021a99276a28597a17251325182a021a07183954375a154a1a251a94121a053a891a851a850a887a3a381a081) = box17503_12_gram987_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x105353925092958292a1a25182312130321021a99276a28597a17251325182a021a07183954375a154a1a251a94121a053a891a851a850a887a3a381a081 box17503_12_gram987_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x105353925092958292a1a25182312130321021a99276a28597a17251325182a021a07183954375a154a1a251a941 box17503_12_gram987_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x105353925092958292a1a25182312130321021a99276a28597a172513251 box17503_12_gram987_run16_eq (box17503_12_gram987_run24_eq)))

def box17503_12_gram987 : Tree 11 := .close 31 0x105353925092958292a1a25182312130321021a99276a28597a17251325182a021a07183954375a154a1a251a94121a053a891a851a850a887a3a381a081
private theorem box17503_12_gram987_checked : box17503_12_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram985_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram987_run (by decide +kernel)

def box17503_12_gram985 : Tree 11 := .split 18 0xa25151a85198954354a15198954354a14381a03153a851a8718384a1a381938190818031 8 10 (-131456694272338) box17503_12_gram986 box17503_12_gram987
private theorem box17503_12_gram985_checked : box17503_12_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram984_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram985_run box17503_12_gram985_left_eq box17503_12_gram985_right_eq box17503_12_gram986_checked box17503_12_gram987_checked

private def box17503_12_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram984_right.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031))).map Grid.toRows)
private def box17503_12_gram988_run0 : Option (Grid 11) := box17503_12_gram988_run0Rows.map Grid.ofRows
private theorem box17503_12_gram988_run0_eq : (box17503_12_gram984_right.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031)) = box17503_12_gram988_run0 := by decide +kernel

private def box17503_12_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram988_run0.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a8))).map Grid.toRows)
private def box17503_12_gram988_run8 : Option (Grid 11) := box17503_12_gram988_run8Rows.map Grid.ofRows
private theorem box17503_12_gram988_run8_eq : (box17503_12_gram988_run0.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a8)) = box17503_12_gram988_run8 := by decide +kernel

private def box17503_12_gram988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram988_run8.bind (run row17503Orientation.signs 4 0x5198a041403195a8))).map Grid.toRows)
private def box17503_12_gram988_run16 : Option (Grid 11) := box17503_12_gram988_run16Rows.map Grid.ofRows
private theorem box17503_12_gram988_run16_eq : (box17503_12_gram988_run8.bind (run row17503Orientation.signs 4 0x5198a041403195a8)) = box17503_12_gram988_run16 := by decide +kernel

private theorem box17503_12_gram988_run : box17503_12_gram984_right.bind (run row17503Orientation.signs 20 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031) = box17503_12_gram988_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031 box17503_12_gram988_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x5198a041403195a8954354a193814381a94153a891a851a8 box17503_12_gram988_run8_eq (box17503_12_gram988_run16_eq))

private def box17503_12_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram988_run16 0 0 8 10 (-131456694272338) false).map Grid.toRows)
private def box17503_12_gram988_left : Option (Grid 11) := box17503_12_gram988_leftRows.map Grid.ofRows
private theorem box17503_12_gram988_left_eq : splitChild? row17503Orientation.signs box17503_12_gram988_run16 0 0 8 10 (-131456694272338) false = box17503_12_gram988_left := by decide +kernel

private def box17503_12_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram988_run16 0 0 8 10 (-131456694272338) true).map Grid.toRows)
private def box17503_12_gram988_right : Option (Grid 11) := box17503_12_gram988_rightRows.map Grid.ofRows
private theorem box17503_12_gram988_right_eq : splitChild? row17503Orientation.signs box17503_12_gram988_run16 0 0 8 10 (-131456694272338) true = box17503_12_gram988_right := by decide +kernel

private def box17503_12_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram988_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a192a14381a251a94121a095a853a891a851a882a5718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram989_run0 : Option (Grid 11) := box17503_12_gram989_run0Rows.map Grid.ofRows
private theorem box17503_12_gram989_run0_eq : (box17503_12_gram988_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a192a14381a251a94121a095a853a891a851a882a5718387a184a140a1a381a081)) = box17503_12_gram989_run0 := by decide +kernel

private def box17503_12_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram989_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a192a14381a251a94121a095a853a891a8))).map Grid.toRows)
private def box17503_12_gram989_run8 : Option (Grid 11) := box17503_12_gram989_run8Rows.map Grid.ofRows
private theorem box17503_12_gram989_run8_eq : (box17503_12_gram989_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a192a14381a251a94121a095a853a891a8)) = box17503_12_gram989_run8 := by decide +kernel

private def box17503_12_gram989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram989_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a1))).map Grid.toRows)
private def box17503_12_gram989_run16 : Option (Grid 11) := box17503_12_gram989_run16Rows.map Grid.ofRows
private theorem box17503_12_gram989_run16_eq : (box17503_12_gram989_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a1)) = box17503_12_gram989_run16 := by decide +kernel

private def box17503_12_gram989_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram989_run16.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0))).map Grid.toRows)
private def box17503_12_gram989_run24 : Option (Grid 11) := box17503_12_gram989_run24Rows.map Grid.ofRows
private theorem box17503_12_gram989_run24_eq : (box17503_12_gram989_run16.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0)) = box17503_12_gram989_run24 := by decide +kernel

private def box17503_12_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram989_run24.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276))).map Grid.toRows)
private def box17503_12_gram989_run32 : Option (Grid 11) := box17503_12_gram989_run32Rows.map Grid.ofRows
private theorem box17503_12_gram989_run32_eq : (box17503_12_gram989_run24.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a042804276)) = box17503_12_gram989_run32 := by decide +kernel

private def box17503_12_gram989_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram989_run32.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_12_gram989_run40 : Option (Grid 11) := box17503_12_gram989_run40Rows.map Grid.ofRows
private theorem box17503_12_gram989_run40_eq : (box17503_12_gram989_run32.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_12_gram989_run40 := by decide +kernel

private theorem box17503_12_gram989_run : box17503_12_gram988_left.bind (run row17503Orientation.signs 42 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a192a14381a251a94121a095a853a891a851a882a5718387a184a140a1a381a081) = box17503_12_gram989_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a192a14381a251a94121a095a853a891a851a882a5718387a184a140a1a381a081 box17503_12_gram989_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a192a14381a251a94121a095a853a891a8 box17503_12_gram989_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a1 box17503_12_gram989_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0 box17503_12_gram989_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a99276a2858243725121a042804276 box17503_12_gram989_run32_eq (box17503_12_gram989_run40_eq)))))

def box17503_12_gram989 : Tree 11 := .close 42 0x312032a921a99276a2858243725121a042804276425375a1a25172514251a041403121a0321064a95198729697a175a174a154a192a14381a251a94121a095a853a891a851a882a5718387a184a140a1a381a081
private theorem box17503_12_gram989_checked : box17503_12_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram988_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram989_run (by decide +kernel)

private def box17503_12_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram988_right.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0519895a851a8))).map Grid.toRows)
private def box17503_12_gram990_run0 : Option (Grid 11) := box17503_12_gram990_run0Rows.map Grid.ofRows
private theorem box17503_12_gram990_run0_eq : (box17503_12_gram988_right.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0519895a851a8)) = box17503_12_gram990_run0 := by decide +kernel

private theorem box17503_12_gram990_run : box17503_12_gram988_right.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0519895a851a8) = box17503_12_gram990_run0 :=
  box17503_12_gram990_run0_eq

private def box17503_12_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram990_run0 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram990_left : Option (Grid 11) := box17503_12_gram990_leftRows.map Grid.ofRows
private theorem box17503_12_gram990_left_eq : splitChild? row17503Orientation.signs box17503_12_gram990_run0 0 0 1 10 (106602408630171) false = box17503_12_gram990_left := by decide +kernel

private def box17503_12_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram990_run0 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram990_right : Option (Grid 11) := box17503_12_gram990_rightRows.map Grid.ofRows
private theorem box17503_12_gram990_right_eq : splitChild? row17503Orientation.signs box17503_12_gram990_run0 0 0 1 10 (106602408630171) true = box17503_12_gram990_right := by decide +kernel

private def box17503_12_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram990_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a897a175a1a081a041))).map Grid.toRows)
private def box17503_12_gram991_run0 : Option (Grid 11) := box17503_12_gram991_run0Rows.map Grid.ofRows
private theorem box17503_12_gram991_run0_eq : (box17503_12_gram990_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a897a175a1a081a041)) = box17503_12_gram991_run0 := by decide +kernel

private def box17503_12_gram991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram991_run0.bind (run row17503Orientation.signs 4 0x312032a921a99276))).map Grid.toRows)
private def box17503_12_gram991_run8 : Option (Grid 11) := box17503_12_gram991_run8Rows.map Grid.ofRows
private theorem box17503_12_gram991_run8_eq : (box17503_12_gram991_run0.bind (run row17503Orientation.signs 4 0x312032a921a99276)) = box17503_12_gram991_run8 := by decide +kernel

private theorem box17503_12_gram991_run : box17503_12_gram990_left.bind (run row17503Orientation.signs 12 0x312032a921a99276a251725121a051a897a175a1a081a041) = box17503_12_gram991_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x312032a921a99276a251725121a051a897a175a1a081a041 box17503_12_gram991_run0_eq (box17503_12_gram991_run8_eq)

def box17503_12_gram991 : Tree 11 := .close 12 0x312032a921a99276a251725121a051a897a175a1a081a041
private theorem box17503_12_gram991_checked : box17503_12_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram990_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram991_run (by decide +kernel)

private def box17503_12_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram990_right.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251a94121a064a953a891a851a8519891a4718387a175a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram992_run0 : Option (Grid 11) := box17503_12_gram992_run0Rows.map Grid.ofRows
private theorem box17503_12_gram992_run0_eq : (box17503_12_gram990_right.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251a94121a064a953a891a851a8519891a4718387a175a184a1a381a081a25121a0)) = box17503_12_gram992_run0 := by decide +kernel

private def box17503_12_gram992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram992_run0.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251a94121a064a953a891a851a8519891a4))).map Grid.toRows)
private def box17503_12_gram992_run8 : Option (Grid 11) := box17503_12_gram992_run8Rows.map Grid.ofRows
private theorem box17503_12_gram992_run8_eq : (box17503_12_gram992_run0.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251a94121a064a953a891a851a8519891a4)) = box17503_12_gram992_run8 := by decide +kernel

private def box17503_12_gram992_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram992_run8.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251))).map Grid.toRows)
private def box17503_12_gram992_run16 : Option (Grid 11) := box17503_12_gram992_run16Rows.map Grid.ofRows
private theorem box17503_12_gram992_run16_eq : (box17503_12_gram992_run8.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251)) = box17503_12_gram992_run16 := by decide +kernel

private def box17503_12_gram992_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram992_run16.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a97296927661945043))).map Grid.toRows)
private def box17503_12_gram992_run24 : Option (Grid 11) := box17503_12_gram992_run24Rows.map Grid.ofRows
private theorem box17503_12_gram992_run24_eq : (box17503_12_gram992_run16.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a97296927661945043)) = box17503_12_gram992_run24 := by decide +kernel

private def box17503_12_gram992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram992_run24.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a2517251325182315021))).map Grid.toRows)
private def box17503_12_gram992_run32 : Option (Grid 11) := box17503_12_gram992_run32Rows.map Grid.ofRows
private theorem box17503_12_gram992_run32_eq : (box17503_12_gram992_run24.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a16571a2714351a2517251325182315021)) = box17503_12_gram992_run32 := by decide +kernel

private def box17503_12_gram992_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram992_run32.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1))).map Grid.toRows)
private def box17503_12_gram992_run40 : Option (Grid 11) := box17503_12_gram992_run40Rows.map Grid.ofRows
private theorem box17503_12_gram992_run40_eq : (box17503_12_gram992_run32.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1)) = box17503_12_gram992_run40 := by decide +kernel

private def box17503_12_gram992_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram992_run40.bind (run row17503Orientation.signs 2 0x80644093))).map Grid.toRows)
private def box17503_12_gram992_run48 : Option (Grid 11) := box17503_12_gram992_run48Rows.map Grid.ofRows
private theorem box17503_12_gram992_run48_eq : (box17503_12_gram992_run40.bind (run row17503Orientation.signs 2 0x80644093)) = box17503_12_gram992_run48 := by decide +kernel

private theorem box17503_12_gram992_run : box17503_12_gram990_right.bind (run row17503Orientation.signs 50 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251a94121a064a953a891a851a8519891a4718387a175a184a1a381a081a25121a0) = box17503_12_gram992_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251a94121a064a953a891a851a8519891a4718387a175a184a1a381a081a25121a0 box17503_12_gram992_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251a94121a064a953a891a851a8519891a4 box17503_12_gram992_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251 box17503_12_gram992_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a97296927661945043 box17503_12_gram992_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x80644093645386926592609263729052605292a16571a2714351a2517251325182315021 box17503_12_gram992_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x80644093645386926592609263729052605292a1 box17503_12_gram992_run40_eq (box17503_12_gram992_run48_eq))))))

def box17503_12_gram992 : Tree 11 := .close 50 0x80644093645386926592609263729052605292a16571a2714351a25172513251823150212130321032a921a9729692766194504397a175a154a192a193819081a2517251a94121a064a953a891a851a8519891a4718387a175a184a1a381a081a25121a0
private theorem box17503_12_gram992_checked : box17503_12_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram990_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram992_run (by decide +kernel)

def box17503_12_gram990 : Tree 11 := .split 7 0xa25121a0a25121a0519895a851a8 1 10 (106602408630171) box17503_12_gram991 box17503_12_gram992
private theorem box17503_12_gram990_checked : box17503_12_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram988_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram990_run box17503_12_gram990_left_eq box17503_12_gram990_right_eq box17503_12_gram991_checked box17503_12_gram992_checked

def box17503_12_gram988 : Tree 11 := .split 20 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031 8 10 (-131456694272338) box17503_12_gram989 box17503_12_gram990
private theorem box17503_12_gram988_checked : box17503_12_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram984_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram988_run box17503_12_gram988_left_eq box17503_12_gram988_right_eq box17503_12_gram989_checked box17503_12_gram990_checked

def box17503_12_gram984 : Tree 11 := .split 2 0x90a1a941 1 8 (163608991697155) box17503_12_gram985 box17503_12_gram988
private theorem box17503_12_gram984_checked : box17503_12_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram980_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram984_run box17503_12_gram984_left_eq box17503_12_gram984_right_eq box17503_12_gram985_checked box17503_12_gram988_checked

def box17503_12_gram980 : Tree 11 := .split 0 0x0 8 10 (-137670265682879) box17503_12_gram981 box17503_12_gram984
private theorem box17503_12_gram980_checked : box17503_12_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram979_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram980_run box17503_12_gram980_left_eq box17503_12_gram980_right_eq box17503_12_gram981_checked box17503_12_gram984_checked

private def box17503_12_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram979_right.bind (run row17503Orientation.signs 7 0x91a4748387a184a190a1a381a941))).map Grid.toRows)
private def box17503_12_gram993_run0 : Option (Grid 11) := box17503_12_gram993_run0Rows.map Grid.ofRows
private theorem box17503_12_gram993_run0_eq : (box17503_12_gram979_right.bind (run row17503Orientation.signs 7 0x91a4748387a184a190a1a381a941)) = box17503_12_gram993_run0 := by decide +kernel

private theorem box17503_12_gram993_run : box17503_12_gram979_right.bind (run row17503Orientation.signs 7 0x91a4748387a184a190a1a381a941) = box17503_12_gram993_run0 :=
  box17503_12_gram993_run0_eq

private def box17503_12_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram993_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram993_left : Option (Grid 11) := box17503_12_gram993_leftRows.map Grid.ofRows
private theorem box17503_12_gram993_left_eq : splitChild? row17503Orientation.signs box17503_12_gram993_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram993_left := by decide +kernel

private def box17503_12_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram993_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram993_right : Option (Grid 11) := box17503_12_gram993_rightRows.map Grid.ofRows
private theorem box17503_12_gram993_right_eq : splitChild? row17503Orientation.signs box17503_12_gram993_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram993_right := by decide +kernel

private def box17503_12_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram993_left.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a85198a69795a397a170a193814381a94175a853a891a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram994_run0 : Option (Grid 11) := box17503_12_gram994_run0Rows.map Grid.ofRows
private theorem box17503_12_gram994_run0_eq : (box17503_12_gram993_left.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a85198a69795a397a170a193814381a94175a853a891a8718387a184a1a381a081)) = box17503_12_gram994_run0 := by decide +kernel

private def box17503_12_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram994_run0.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a85198a69795a397a170a193814381a941))).map Grid.toRows)
private def box17503_12_gram994_run8 : Option (Grid 11) := box17503_12_gram994_run8Rows.map Grid.ofRows
private theorem box17503_12_gram994_run8_eq : (box17503_12_gram994_run0.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a85198a69795a397a170a193814381a941)) = box17503_12_gram994_run8 := by decide +kernel

private def box17503_12_gram994_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram994_run8.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a8))).map Grid.toRows)
private def box17503_12_gram994_run16 : Option (Grid 11) := box17503_12_gram994_run16Rows.map Grid.ofRows
private theorem box17503_12_gram994_run16_eq : (box17503_12_gram994_run8.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a8)) = box17503_12_gram994_run16 := by decide +kernel

private def box17503_12_gram994_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram994_run16.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098))).map Grid.toRows)
private def box17503_12_gram994_run24 : Option (Grid 11) := box17503_12_gram994_run24Rows.map Grid.ofRows
private theorem box17503_12_gram994_run24_eq : (box17503_12_gram994_run16.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098)) = box17503_12_gram994_run24 := by decide +kernel

private def box17503_12_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram994_run24.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a950989076))).map Grid.toRows)
private def box17503_12_gram994_run32 : Option (Grid 11) := box17503_12_gram994_run32Rows.map Grid.ofRows
private theorem box17503_12_gram994_run32_eq : (box17503_12_gram994_run24.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630652063105098907661946084605265718690648061a950989076)) = box17503_12_gram994_run32 := by decide +kernel

private def box17503_12_gram994_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram994_run32.bind (run row17503Orientation.signs 8 0x605265a16081a67150616180863065206310509890766194))).map Grid.toRows)
private def box17503_12_gram994_run40 : Option (Grid 11) := box17503_12_gram994_run40Rows.map Grid.ofRows
private theorem box17503_12_gram994_run40_eq : (box17503_12_gram994_run32.bind (run row17503Orientation.signs 8 0x605265a16081a67150616180863065206310509890766194)) = box17503_12_gram994_run40 := by decide +kernel

private def box17503_12_gram994_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram994_run40.bind (run row17503Orientation.signs 4 0x605265a16081a671))).map Grid.toRows)
private def box17503_12_gram994_run48 : Option (Grid 11) := box17503_12_gram994_run48Rows.map Grid.ofRows
private theorem box17503_12_gram994_run48_eq : (box17503_12_gram994_run40.bind (run row17503Orientation.signs 4 0x605265a16081a671)) = box17503_12_gram994_run48 := by decide +kernel

private theorem box17503_12_gram994_run : box17503_12_gram993_left.bind (run row17503Orientation.signs 52 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a85198a69795a397a170a193814381a94175a853a891a8718387a184a1a381a081) = box17503_12_gram994_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a85198a69795a397a170a193814381a94175a853a891a8718387a184a1a381a081 box17503_12_gram994_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a85198a69795a397a170a193814381a941 box17503_12_gram994_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a8 box17503_12_gram994_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098 box17503_12_gram994_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x605265a16081a671506161808630652063105098907661946084605265718690648061a950989076 box17503_12_gram994_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x605265a16081a67150616180863065206310509890766194 box17503_12_gram994_run40_eq (box17503_12_gram994_run48_eq))))))

def box17503_12_gram994 : Tree 11 := .close 52 0x605265a16081a671506161808630652063105098907661946084605265718690648061a9509890766084605275a1a6718671657151985098619475a19031403164a961a995a893a85198a69795a397a170a193814381a94175a853a891a8718387a184a1a381a081
private theorem box17503_12_gram994_checked : box17503_12_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram993_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram994_run (by decide +kernel)

private def box17503_12_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram993_right.bind (run row17503Orientation.signs 6 0x619464a961a9a94153a891a8))).map Grid.toRows)
private def box17503_12_gram995_run0 : Option (Grid 11) := box17503_12_gram995_run0Rows.map Grid.ofRows
private theorem box17503_12_gram995_run0_eq : (box17503_12_gram993_right.bind (run row17503Orientation.signs 6 0x619464a961a9a94153a891a8)) = box17503_12_gram995_run0 := by decide +kernel

private theorem box17503_12_gram995_run : box17503_12_gram993_right.bind (run row17503Orientation.signs 6 0x619464a961a9a94153a891a8) = box17503_12_gram995_run0 :=
  box17503_12_gram995_run0_eq

private def box17503_12_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram995_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram995_left : Option (Grid 11) := box17503_12_gram995_leftRows.map Grid.ofRows
private theorem box17503_12_gram995_left_eq : splitChild? row17503Orientation.signs box17503_12_gram995_run0 0 0 1 8 (163608991697155) false = box17503_12_gram995_left := by decide +kernel

private def box17503_12_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram995_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram995_right : Option (Grid 11) := box17503_12_gram995_rightRows.map Grid.ofRows
private theorem box17503_12_gram995_right_eq : splitChild? row17503Orientation.signs box17503_12_gram995_run0 0 0 1 8 (163608991697155) true = box17503_12_gram995_right := by decide +kernel

private def box17503_12_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram995_left.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a1438170818671403195a853a851a8519895a3718384a140a1a38193814381a08190818031))).map Grid.toRows)
private def box17503_12_gram996_run0 : Option (Grid 11) := box17503_12_gram996_run0Rows.map Grid.ofRows
private theorem box17503_12_gram996_run0_eq : (box17503_12_gram995_left.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a1438170818671403195a853a851a8519895a3718384a140a1a38193814381a08190818031)) = box17503_12_gram996_run0 := by decide +kernel

private def box17503_12_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram996_run0.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a1438170818671403195a853a851a8519895a37183))).map Grid.toRows)
private def box17503_12_gram996_run8 : Option (Grid 11) := box17503_12_gram996_run8Rows.map Grid.ofRows
private theorem box17503_12_gram996_run8_eq : (box17503_12_gram996_run0.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a1438170818671403195a853a851a8519895a37183)) = box17503_12_gram996_run8 := by decide +kernel

private def box17503_12_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram996_run8.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a143817081))).map Grid.toRows)
private def box17503_12_gram996_run16 : Option (Grid 11) := box17503_12_gram996_run16Rows.map Grid.ofRows
private theorem box17503_12_gram996_run16_eq : (box17503_12_gram996_run8.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a143817081)) = box17503_12_gram996_run16 := by decide +kernel

private def box17503_12_gram996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram996_run16.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a165714031))).map Grid.toRows)
private def box17503_12_gram996_run24 : Option (Grid 11) := box17503_12_gram996_run24Rows.map Grid.ofRows
private theorem box17503_12_gram996_run24_eq : (box17503_12_gram996_run16.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a165714031)) = box17503_12_gram996_run24 := by decide +kernel

private def box17503_12_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram996_run24.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571))).map Grid.toRows)
private def box17503_12_gram996_run32 : Option (Grid 11) := box17503_12_gram996_run32Rows.map Grid.ofRows
private theorem box17503_12_gram996_run32_eq : (box17503_12_gram996_run24.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161206194a67460526571)) = box17503_12_gram996_run32 := by decide +kernel

private def box17503_12_gram996_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram996_run32.bind (run row17503Orientation.signs 4 0x10a7a09670969076))).map Grid.toRows)
private def box17503_12_gram996_run40 : Option (Grid 11) := box17503_12_gram996_run40Rows.map Grid.ofRows
private theorem box17503_12_gram996_run40_eq : (box17503_12_gram996_run32.bind (run row17503Orientation.signs 4 0x10a7a09670969076)) = box17503_12_gram996_run40 := by decide +kernel

private theorem box17503_12_gram996_run : box17503_12_gram995_left.bind (run row17503Orientation.signs 44 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a1438170818671403195a853a851a8519895a3718384a140a1a38193814381a08190818031) = box17503_12_gram996_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a1438170818671403195a853a851a8519895a3718384a140a1a38193814381a08190818031 box17503_12_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a1438170818671403195a853a851a8519895a37183 box17503_12_gram996_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a143817081 box17503_12_gram996_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a165714031 box17503_12_gram996_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x10a7a096709690766052a671657161206194a67460526571 box17503_12_gram996_run32_eq (box17503_12_gram996_run40_eq)))))

def box17503_12_gram996 : Tree 11 := .close 44 0x10a7a096709690766052a671657161206194a67460526571648061205043605275a154a1657140315198504397a175a174a154a1438170818671403195a853a851a8519895a3718384a140a1a38193814381a08190818031
private theorem box17503_12_gram996_checked : box17503_12_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram995_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram996_run (by decide +kernel)

private def box17503_12_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram995_right.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031))).map Grid.toRows)
private def box17503_12_gram997_run0 : Option (Grid 11) := box17503_12_gram997_run0Rows.map Grid.ofRows
private theorem box17503_12_gram997_run0_eq : (box17503_12_gram995_right.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031)) = box17503_12_gram997_run0 := by decide +kernel

private def box17503_12_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram997_run0.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a941403153a891a851a8519895a3718387a184a1))).map Grid.toRows)
private def box17503_12_gram997_run8 : Option (Grid 11) := box17503_12_gram997_run8Rows.map Grid.ofRows
private theorem box17503_12_gram997_run8_eq : (box17503_12_gram997_run0.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a941403153a891a851a8519895a3718387a184a1)) = box17503_12_gram997_run8 := by decide +kernel

private def box17503_12_gram997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram997_run8.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a9414031))).map Grid.toRows)
private def box17503_12_gram997_run16 : Option (Grid 11) := box17503_12_gram997_run16Rows.map Grid.ofRows
private theorem box17503_12_gram997_run16_eq : (box17503_12_gram997_run8.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a9414031)) = box17503_12_gram997_run16 := by decide +kernel

private def box17503_12_gram997_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram997_run16.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571403164a961a951986194708395435043))).map Grid.toRows)
private def box17503_12_gram997_run24 : Option (Grid 11) := box17503_12_gram997_run24Rows.map Grid.ofRows
private theorem box17503_12_gram997_run24_eq : (box17503_12_gram997_run16.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571403164a961a951986194708395435043)) = box17503_12_gram997_run24 := by decide +kernel

private def box17503_12_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram997_run24.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571))).map Grid.toRows)
private def box17503_12_gram997_run32 : Option (Grid 11) := box17503_12_gram997_run32Rows.map Grid.ofRows
private theorem box17503_12_gram997_run32_eq : (box17503_12_gram997_run24.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571)) = box17503_12_gram997_run32 := by decide +kernel

private def box17503_12_gram997_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram997_run32.bind (run row17503Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box17503_12_gram997_run40 : Option (Grid 11) := box17503_12_gram997_run40Rows.map Grid.ofRows
private theorem box17503_12_gram997_run40_eq : (box17503_12_gram997_run32.bind (run row17503Orientation.signs 2 0x80646052)) = box17503_12_gram997_run40 := by decide +kernel

private theorem box17503_12_gram997_run : box17503_12_gram995_right.bind (run row17503Orientation.signs 42 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031) = box17503_12_gram997_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031 box17503_12_gram997_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a941403153a891a851a8519895a3718387a184a1 box17503_12_gram997_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a9414031 box17503_12_gram997_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8064605265718690648090766194605275a16571403164a961a951986194708395435043 box17503_12_gram997_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8064605265718690648090766194605275a16571 box17503_12_gram997_run32_eq (box17503_12_gram997_run40_eq)))))

def box17503_12_gram997 : Tree 11 := .close 42 0x8064605265718690648090766194605275a16571403164a961a95198619470839543504397a175a154a170a143818671a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031
private theorem box17503_12_gram997_checked : box17503_12_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram995_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram997_run (by decide +kernel)

def box17503_12_gram995 : Tree 11 := .split 6 0x619464a961a9a94153a891a8 1 8 (163608991697155) box17503_12_gram996 box17503_12_gram997
private theorem box17503_12_gram995_checked : box17503_12_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram993_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram995_run box17503_12_gram995_left_eq box17503_12_gram995_right_eq box17503_12_gram996_checked box17503_12_gram997_checked

def box17503_12_gram993 : Tree 11 := .split 7 0x91a4748387a184a190a1a381a941 8 10 (-137670265682879) box17503_12_gram994 box17503_12_gram995
private theorem box17503_12_gram993_checked : box17503_12_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram979_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram993_run box17503_12_gram993_left_eq box17503_12_gram993_right_eq box17503_12_gram994_checked box17503_12_gram995_checked

def box17503_12_gram979 : Tree 11 := .split 4 0x438184a1a0818031 1 10 (112815980040712) box17503_12_gram980 box17503_12_gram993
private theorem box17503_12_gram979_checked : box17503_12_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram978_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram979_run box17503_12_gram979_left_eq box17503_12_gram979_right_eq box17503_12_gram980_checked box17503_12_gram993_checked

private def box17503_12_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram978_right.bind (run row17503Orientation.signs 7 0x53a891a887a1a3819381a0818431))).map Grid.toRows)
private def box17503_12_gram998_run0 : Option (Grid 11) := box17503_12_gram998_run0Rows.map Grid.ofRows
private theorem box17503_12_gram998_run0_eq : (box17503_12_gram978_right.bind (run row17503Orientation.signs 7 0x53a891a887a1a3819381a0818431)) = box17503_12_gram998_run0 := by decide +kernel

private theorem box17503_12_gram998_run : box17503_12_gram978_right.bind (run row17503Orientation.signs 7 0x53a891a887a1a3819381a0818431) = box17503_12_gram998_run0 :=
  box17503_12_gram998_run0_eq

private def box17503_12_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram998_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram998_left : Option (Grid 11) := box17503_12_gram998_leftRows.map Grid.ofRows
private theorem box17503_12_gram998_left_eq : splitChild? row17503Orientation.signs box17503_12_gram998_run0 0 0 1 10 (112815980040712) false = box17503_12_gram998_left := by decide +kernel

private def box17503_12_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram998_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram998_right : Option (Grid 11) := box17503_12_gram998_rightRows.map Grid.ofRows
private theorem box17503_12_gram998_right_eq : splitChild? row17503Orientation.signs box17503_12_gram998_run0 0 0 1 10 (112815980040712) true = box17503_12_gram998_right := by decide +kernel

private def box17503_12_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram998_left.bind (run row17503Orientation.signs 8 0x3210429692a121a0a04140316194438164a961a995a384a1a941a310a210))).map Grid.toRows)
private def box17503_12_gram999_run0 : Option (Grid 11) := box17503_12_gram999_run0Rows.map Grid.ofRows
private theorem box17503_12_gram999_run0_eq : (box17503_12_gram998_left.bind (run row17503Orientation.signs 8 0x3210429692a121a0a04140316194438164a961a995a384a1a941a310a210)) = box17503_12_gram999_run0 := by decide +kernel

private def box17503_12_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram999_run0.bind (run row17503Orientation.signs 7 0x3210429692a121a0a04140316194))).map Grid.toRows)
private def box17503_12_gram999_run8 : Option (Grid 11) := box17503_12_gram999_run8Rows.map Grid.ofRows
private theorem box17503_12_gram999_run8_eq : (box17503_12_gram999_run0.bind (run row17503Orientation.signs 7 0x3210429692a121a0a04140316194)) = box17503_12_gram999_run8 := by decide +kernel

private theorem box17503_12_gram999_run : box17503_12_gram998_left.bind (run row17503Orientation.signs 15 0x3210429692a121a0a04140316194438164a961a995a384a1a941a310a210) = box17503_12_gram999_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x3210429692a121a0a04140316194438164a961a995a384a1a941a310a210 box17503_12_gram999_run0_eq (box17503_12_gram999_run8_eq)

private def box17503_12_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram999_run8 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram999_left : Option (Grid 11) := box17503_12_gram999_leftRows.map Grid.ofRows
private theorem box17503_12_gram999_left_eq : splitChild? row17503Orientation.signs box17503_12_gram999_run8 0 0 8 10 (-137670265682879) false = box17503_12_gram999_left := by decide +kernel

private def box17503_12_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram999_run8 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram999_right : Option (Grid 11) := box17503_12_gram999_rightRows.map Grid.ofRows
private theorem box17503_12_gram999_right_eq : splitChild? row17503Orientation.signs box17503_12_gram999_run8 0 0 8 10 (-137670265682879) true = box17503_12_gram999_right := by decide +kernel

private def box17503_12_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram999_left.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_12_gram1000_run0 : Option (Grid 11) := box17503_12_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1000_run0_eq : (box17503_12_gram999_left.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_12_gram1000_run0 := by decide +kernel

private theorem box17503_12_gram1000_run : box17503_12_gram999_left.bind (run row17503Orientation.signs 1 0x41a8) = box17503_12_gram1000_run0 :=
  box17503_12_gram1000_run0_eq

def box17503_12_gram1000 : Tree 11 := .close 1 0x41a8
private theorem box17503_12_gram1000_checked : box17503_12_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram999_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1000_run (by decide +kernel)

private def box17503_12_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram999_right.bind (run row17503Orientation.signs 3 0x54a195a851a8))).map Grid.toRows)
private def box17503_12_gram1001_run0 : Option (Grid 11) := box17503_12_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1001_run0_eq : (box17503_12_gram999_right.bind (run row17503Orientation.signs 3 0x54a195a851a8)) = box17503_12_gram1001_run0 := by decide +kernel

private theorem box17503_12_gram1001_run : box17503_12_gram999_right.bind (run row17503Orientation.signs 3 0x54a195a851a8) = box17503_12_gram1001_run0 :=
  box17503_12_gram1001_run0_eq

private def box17503_12_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1001_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1001_left : Option (Grid 11) := box17503_12_gram1001_leftRows.map Grid.ofRows
private theorem box17503_12_gram1001_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1001_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1001_left := by decide +kernel

private def box17503_12_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1001_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1001_right : Option (Grid 11) := box17503_12_gram1001_rightRows.map Grid.ofRows
private theorem box17503_12_gram1001_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1001_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1001_right := by decide +kernel

private def box17503_12_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1001_left.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a2858243504397a175a142a14381a2514251a34121a0a2105198718384a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram1002_run0 : Option (Grid 11) := box17503_12_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1002_run0_eq : (box17503_12_gram1001_left.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a2858243504397a175a142a14381a2514251a34121a0a2105198718384a1a3814381a0818031)) = box17503_12_gram1002_run0 := by decide +kernel

private def box17503_12_gram1002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1002_run0.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a2858243504397a175a142a14381a2514251a34121a0))).map Grid.toRows)
private def box17503_12_gram1002_run8 : Option (Grid 11) := box17503_12_gram1002_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1002_run8_eq : (box17503_12_gram1002_run0.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a2858243504397a175a142a14381a2514251a34121a0)) = box17503_12_gram1002_run8 := by decide +kernel

private def box17503_12_gram1002_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1002_run8.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a28582435043))).map Grid.toRows)
private def box17503_12_gram1002_run16 : Option (Grid 11) := box17503_12_gram1002_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1002_run16_eq : (box17503_12_gram1002_run8.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a28582435043)) = box17503_12_gram1002_run16 := by decide +kernel

private def box17503_12_gram1002_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1002_run16.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130))).map Grid.toRows)
private def box17503_12_gram1002_run24 : Option (Grid 11) := box17503_12_gram1002_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1002_run24_eq : (box17503_12_gram1002_run16.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130)) = box17503_12_gram1002_run24 := by decide +kernel

private def box17503_12_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1002_run24.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261))).map Grid.toRows)
private def box17503_12_gram1002_run32 : Option (Grid 11) := box17503_12_gram1002_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1002_run32_eq : (box17503_12_gram1002_run24.bind (run row17503Orientation.signs 8 0x605465a354a35463a643648260825082a372637286523281a2717261)) = box17503_12_gram1002_run32 := by decide +kernel

private def box17503_12_gram1002_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1002_run32.bind (run row17503Orientation.signs 6 0x605465a354a35463a6436482))).map Grid.toRows)
private def box17503_12_gram1002_run40 : Option (Grid 11) := box17503_12_gram1002_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1002_run40_eq : (box17503_12_gram1002_run32.bind (run row17503Orientation.signs 6 0x605465a354a35463a6436482)) = box17503_12_gram1002_run40 := by decide +kernel

private theorem box17503_12_gram1002_run : box17503_12_gram1001_left.bind (run row17503Orientation.signs 46 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a2858243504397a175a142a14381a2514251a34121a0a2105198718384a1a3814381a0818031) = box17503_12_gram1002_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a2858243504397a175a142a14381a2514251a34121a0a2105198718384a1a3814381a0818031 box17503_12_gram1002_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a2858243504397a175a142a14381a2514251a34121a0 box17503_12_gram1002_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a28582435043 box17503_12_gram1002_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130 box17503_12_gram1002_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x605465a354a35463a643648260825082a372637286523281a2717261 box17503_12_gram1002_run32_eq (box17503_12_gram1002_run40_eq)))))

def box17503_12_gram1002 : Tree 11 := .close 46 0x605465a354a35463a643648260825082a372637286523281a2717261a2517251823140316521502142802130321053a832a8a69782a5a2858243504397a175a142a14381a2514251a34121a0a2105198718384a1a3814381a0818031
private theorem box17503_12_gram1002_checked : box17503_12_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1001_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1002_run (by decide +kernel)

private def box17503_12_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1001_right.bind (run row17503Orientation.signs 3 0xa18484a18431))).map Grid.toRows)
private def box17503_12_gram1003_run0 : Option (Grid 11) := box17503_12_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1003_run0_eq : (box17503_12_gram1001_right.bind (run row17503Orientation.signs 3 0xa18484a18431)) = box17503_12_gram1003_run0 := by decide +kernel

private theorem box17503_12_gram1003_run : box17503_12_gram1001_right.bind (run row17503Orientation.signs 3 0xa18484a18431) = box17503_12_gram1003_run0 :=
  box17503_12_gram1003_run0_eq

def box17503_12_gram1003 : Tree 11 := .close 3 0xa18484a18431
private theorem box17503_12_gram1003_checked : box17503_12_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1001_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1003_run (by decide +kernel)

def box17503_12_gram1001 : Tree 11 := .split 3 0x54a195a851a8 1 8 (187740317091245) box17503_12_gram1002 box17503_12_gram1003
private theorem box17503_12_gram1001_checked : box17503_12_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram999_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1001_run box17503_12_gram1001_left_eq box17503_12_gram1001_right_eq box17503_12_gram1002_checked box17503_12_gram1003_checked

def box17503_12_gram999 : Tree 11 := .split 15 0x3210429692a121a0a04140316194438164a961a995a384a1a941a310a210 8 10 (-137670265682879) box17503_12_gram1000 box17503_12_gram1001
private theorem box17503_12_gram999_checked : box17503_12_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram998_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram999_run box17503_12_gram999_left_eq box17503_12_gram999_right_eq box17503_12_gram1000_checked box17503_12_gram1001_checked

private def box17503_12_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram998_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285824384a142a1a39143919381a941934142a021a0a210421091a891a440a1a081))).map Grid.toRows)
private def box17503_12_gram1004_run0 : Option (Grid 11) := box17503_12_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1004_run0_eq : (box17503_12_gram998_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285824384a142a1a39143919381a941934142a021a0a210421091a891a440a1a081)) = box17503_12_gram1004_run0 := by decide +kernel

private def box17503_12_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1004_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285824384a142a1a39143919381a9419341))).map Grid.toRows)
private def box17503_12_gram1004_run8 : Option (Grid 11) := box17503_12_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1004_run8_eq : (box17503_12_gram1004_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285824384a142a1a39143919381a9419341)) = box17503_12_gram1004_run8 := by decide +kernel

private def box17503_12_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1004_run8.bind (run row17503Orientation.signs 5 0x321021a932a882a5a285))).map Grid.toRows)
private def box17503_12_gram1004_run16 : Option (Grid 11) := box17503_12_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1004_run16_eq : (box17503_12_gram1004_run8.bind (run row17503Orientation.signs 5 0x321021a932a882a5a285)) = box17503_12_gram1004_run16 := by decide +kernel

private theorem box17503_12_gram1004_run : box17503_12_gram998_right.bind (run row17503Orientation.signs 21 0x321021a932a882a5a285824384a142a1a39143919381a941934142a021a0a210421091a891a440a1a081) = box17503_12_gram1004_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321021a932a882a5a285824384a142a1a39143919381a941934142a021a0a210421091a891a440a1a081 box17503_12_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a882a5a285824384a142a1a39143919381a9419341 box17503_12_gram1004_run8_eq (box17503_12_gram1004_run16_eq))

def box17503_12_gram1004 : Tree 11 := .close 21 0x321021a932a882a5a285824384a142a1a39143919381a941934142a021a0a210421091a891a440a1a081
private theorem box17503_12_gram1004_checked : box17503_12_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram998_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1004_run (by decide +kernel)

def box17503_12_gram998 : Tree 11 := .split 7 0x53a891a887a1a3819381a0818431 1 10 (112815980040712) box17503_12_gram999 box17503_12_gram1004
private theorem box17503_12_gram998_checked : box17503_12_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram978_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram998_run box17503_12_gram998_left_eq box17503_12_gram998_right_eq box17503_12_gram999_checked box17503_12_gram1004_checked

def box17503_12_gram978 : Tree 11 := .split 6 0x9031938191a882a5a28587a1 1 8 (175674654394200) box17503_12_gram979 box17503_12_gram998
theorem box17503_12_gram978_checked : box17503_12_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram977_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram978_run box17503_12_gram978_left_eq box17503_12_gram978_right_eq box17503_12_gram979_checked box17503_12_gram998_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
