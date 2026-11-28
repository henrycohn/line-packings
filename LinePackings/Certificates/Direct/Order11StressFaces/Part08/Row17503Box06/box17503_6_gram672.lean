module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram616_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_6_gram672_run0 : Option (Grid 11) := box17503_6_gram672_run0Rows.map Grid.ofRows
private theorem box17503_6_gram672_run0_eq : (box17503_6_gram616_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_6_gram672_run0 := by decide +kernel

private theorem box17503_6_gram672_run : box17503_6_gram616_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_6_gram672_run0 :=
  box17503_6_gram672_run0_eq

private def box17503_6_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram672_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram672_left : Option (Grid 11) := box17503_6_gram672_leftRows.map Grid.ofRows
private theorem box17503_6_gram672_left_eq : splitChild? row17503Orientation.signs box17503_6_gram672_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram672_left := by decide +kernel

private def box17503_6_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram672_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram672_right : Option (Grid 11) := box17503_6_gram672_rightRows.map Grid.ofRows
private theorem box17503_6_gram672_right_eq : splitChild? row17503Orientation.signs box17503_6_gram672_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram672_right := by decide +kernel

private def box17503_6_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram672_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_6_gram673_run0 : Option (Grid 11) := box17503_6_gram673_run0Rows.map Grid.ofRows
private theorem box17503_6_gram673_run0_eq : (box17503_6_gram672_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_6_gram673_run0 := by decide +kernel

private theorem box17503_6_gram673_run : box17503_6_gram672_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_6_gram673_run0 :=
  box17503_6_gram673_run0_eq

private def box17503_6_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram673_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram673_left : Option (Grid 11) := box17503_6_gram673_leftRows.map Grid.ofRows
private theorem box17503_6_gram673_left_eq : splitChild? row17503Orientation.signs box17503_6_gram673_run0 0 0 1 8 (172583114980650) false = box17503_6_gram673_left := by decide +kernel

private def box17503_6_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram673_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram673_right : Option (Grid 11) := box17503_6_gram673_rightRows.map Grid.ofRows
private theorem box17503_6_gram673_right_eq : splitChild? row17503Orientation.signs box17503_6_gram673_run0 0 0 1 8 (172583114980650) true = box17503_6_gram673_right := by decide +kernel

private def box17503_6_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram673_left.bind (run row17503Orientation.signs 7 0x53a8a371718387a19381a0818031))).map Grid.toRows)
private def box17503_6_gram674_run0 : Option (Grid 11) := box17503_6_gram674_run0Rows.map Grid.ofRows
private theorem box17503_6_gram674_run0_eq : (box17503_6_gram673_left.bind (run row17503Orientation.signs 7 0x53a8a371718387a19381a0818031)) = box17503_6_gram674_run0 := by decide +kernel

private theorem box17503_6_gram674_run : box17503_6_gram673_left.bind (run row17503Orientation.signs 7 0x53a8a371718387a19381a0818031) = box17503_6_gram674_run0 :=
  box17503_6_gram674_run0_eq

private def box17503_6_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram674_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram674_left : Option (Grid 11) := box17503_6_gram674_leftRows.map Grid.ofRows
private theorem box17503_6_gram674_left_eq : splitChild? row17503Orientation.signs box17503_6_gram674_run0 0 0 1 10 (133628207861626) false = box17503_6_gram674_left := by decide +kernel

private def box17503_6_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram674_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram674_right : Option (Grid 11) := box17503_6_gram674_rightRows.map Grid.ofRows
private theorem box17503_6_gram674_right_eq : splitChild? row17503Orientation.signs box17503_6_gram674_run0 0 0 1 10 (133628207861626) true = box17503_6_gram674_right := by decide +kernel

private def box17503_6_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram674_left.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a140315198a6976194954354a1438164a953a8519895a397a187a184a1a371a941))).map Grid.toRows)
private def box17503_6_gram675_run0 : Option (Grid 11) := box17503_6_gram675_run0Rows.map Grid.ofRows
private theorem box17503_6_gram675_run0_eq : (box17503_6_gram674_left.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a140315198a6976194954354a1438164a953a8519895a397a187a184a1a371a941)) = box17503_6_gram675_run0 := by decide +kernel

private def box17503_6_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram675_run0.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a140315198a6976194954354a1438164a9))).map Grid.toRows)
private def box17503_6_gram675_run8 : Option (Grid 11) := box17503_6_gram675_run8Rows.map Grid.ofRows
private theorem box17503_6_gram675_run8_eq : (box17503_6_gram675_run0.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a140315198a6976194954354a1438164a9)) = box17503_6_gram675_run8 := by decide +kernel

private def box17503_6_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram675_run8.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a1))).map Grid.toRows)
private def box17503_6_gram675_run16 : Option (Grid 11) := box17503_6_gram675_run16Rows.map Grid.ofRows
private theorem box17503_6_gram675_run16_eq : (box17503_6_gram675_run8.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a1)) = box17503_6_gram675_run16 := by decide +kernel

private def box17503_6_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram675_run16.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a15198))).map Grid.toRows)
private def box17503_6_gram675_run24 : Option (Grid 11) := box17503_6_gram675_run24Rows.map Grid.ofRows
private theorem box17503_6_gram675_run24_eq : (box17503_6_gram675_run16.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a15198)) = box17503_6_gram675_run24 := by decide +kernel

private def box17503_6_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram675_run24.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a2717261613021306320321021766194615260526571648061206194605286716571648061206052867165716120))).map Grid.toRows)
private def box17503_6_gram675_run32 : Option (Grid 11) := box17503_6_gram675_run32Rows.map Grid.ofRows
private theorem box17503_6_gram675_run32_eq : (box17503_6_gram675_run24.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a2717261613021306320321021766194615260526571648061206194605286716571648061206052867165716120)) = box17503_6_gram675_run32 := by decide +kernel

private def box17503_6_gram675_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram675_run32.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a27172616130213063203210217661946152605265716480612061946052))).map Grid.toRows)
private def box17503_6_gram675_run40 : Option (Grid 11) := box17503_6_gram675_run40Rows.map Grid.ofRows
private theorem box17503_6_gram675_run40_eq : (box17503_6_gram675_run32.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a27172616130213063203210217661946152605265716480612061946052)) = box17503_6_gram675_run40 := by decide +kernel

private def box17503_6_gram675_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram675_run40.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176))).map Grid.toRows)
private def box17503_6_gram675_run48 : Option (Grid 11) := box17503_6_gram675_run48Rows.map Grid.ofRows
private theorem box17503_6_gram675_run48_eq : (box17503_6_gram675_run40.bind (run row17503Orientation.signs 8 0x908590625062605292a160a1a6716571a271726161302130632032102176)) = box17503_6_gram675_run48 := by decide +kernel

private def box17503_6_gram675_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram675_run48.bind (run row17503Orientation.signs 7 0x908590625062605292a160a1a671))).map Grid.toRows)
private def box17503_6_gram675_run56 : Option (Grid 11) := box17503_6_gram675_run56Rows.map Grid.ofRows
private theorem box17503_6_gram675_run56_eq : (box17503_6_gram675_run48.bind (run row17503Orientation.signs 7 0x908590625062605292a160a1a671)) = box17503_6_gram675_run56 := by decide +kernel

private theorem box17503_6_gram675_run : box17503_6_gram674_left.bind (run row17503Orientation.signs 63 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a140315198a6976194954354a1438164a953a8519895a397a187a184a1a371a941) = box17503_6_gram675_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a140315198a6976194954354a1438164a953a8519895a397a187a184a1a371a941 box17503_6_gram675_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a140315198a6976194954354a1438164a9 box17503_6_gram675_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a1 box17503_6_gram675_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a15198 box17503_6_gram675_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x908590625062605292a160a1a6716571a2717261613021306320321021766194615260526571648061206194605286716571648061206052867165716120 box17503_6_gram675_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x908590625062605292a160a1a6716571a27172616130213063203210217661946152605265716480612061946052 box17503_6_gram675_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x908590625062605292a160a1a6716571a271726161302130632032102176 box17503_6_gram675_run48_eq (box17503_6_gram675_run56_eq)))))))

def box17503_6_gram675 : Tree 11 := .close 63 0x908590625062605292a160a1a6716571a271726161302130632032102176619461526052657164806120619460528671657164806120605286716571612060526571612060526571725175a1519895a850a89543504354a15198954354a140315198a6976194954354a1438164a953a8519895a397a187a184a1a371a941
private theorem box17503_6_gram675_checked : box17503_6_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram674_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram675_run (by decide +kernel)

private def box17503_6_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram674_right.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_6_gram676_run0 : Option (Grid 11) := box17503_6_gram676_run0Rows.map Grid.ofRows
private theorem box17503_6_gram676_run0_eq : (box17503_6_gram674_right.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941)) = box17503_6_gram676_run0 := by decide +kernel

private def box17503_6_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram676_run0.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381a941a31064a975a853a891a8519891a4))).map Grid.toRows)
private def box17503_6_gram676_run8 : Option (Grid 11) := box17503_6_gram676_run8Rows.map Grid.ofRows
private theorem box17503_6_gram676_run8_eq : (box17503_6_gram676_run0.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381a941a31064a975a853a891a8519891a4)) = box17503_6_gram676_run8 := by decide +kernel

private def box17503_6_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram676_run8.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381))).map Grid.toRows)
private def box17503_6_gram676_run16 : Option (Grid 11) := box17503_6_gram676_run16Rows.map Grid.ofRows
private theorem box17503_6_gram676_run16_eq : (box17503_6_gram676_run8.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381)) = box17503_6_gram676_run16 := by decide +kernel

private def box17503_6_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram676_run16.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084605275a1867165719031503164a961a9))).map Grid.toRows)
private def box17503_6_gram676_run24 : Option (Grid 11) := box17503_6_gram676_run24Rows.map Grid.ofRows
private theorem box17503_6_gram676_run24_eq : (box17503_6_gram676_run16.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084605275a1867165719031503164a961a9)) = box17503_6_gram676_run24 := by decide +kernel

private def box17503_6_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram676_run24.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084))).map Grid.toRows)
private def box17503_6_gram676_run32 : Option (Grid 11) := box17503_6_gram676_run32Rows.map Grid.ofRows
private theorem box17503_6_gram676_run32_eq : (box17503_6_gram676_run24.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946084)) = box17503_6_gram676_run32 := by decide +kernel

private def box17503_6_gram676_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram676_run32.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_6_gram676_run40 : Option (Grid 11) := box17503_6_gram676_run40Rows.map Grid.ofRows
private theorem box17503_6_gram676_run40_eq : (box17503_6_gram676_run32.bind (run row17503Orientation.signs 1 0x6052)) = box17503_6_gram676_run40 := by decide +kernel

private theorem box17503_6_gram676_run : box17503_6_gram674_right.bind (run row17503Orientation.signs 41 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941) = box17503_6_gram676_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941 box17503_6_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381a941a31064a975a853a891a8519891a4 box17503_6_gram676_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381 box17503_6_gram676_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x605260816571869061205098907661946084605275a1867165719031503164a961a9 box17503_6_gram676_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x605260816571869061205098907661946084 box17503_6_gram676_run32_eq (box17503_6_gram676_run40_eq)))))

def box17503_6_gram676 : Tree 11 := .close 41 0x605260816571869061205098907661946084605275a1867165719031503164a961a953a85198619495a397a175a170a19381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941
private theorem box17503_6_gram676_checked : box17503_6_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram674_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram676_run (by decide +kernel)

def box17503_6_gram674 : Tree 11 := .split 7 0x53a8a371718387a19381a0818031 1 10 (133628207861626) box17503_6_gram675 box17503_6_gram676
private theorem box17503_6_gram674_checked : box17503_6_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram673_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram674_run box17503_6_gram674_left_eq box17503_6_gram674_right_eq box17503_6_gram675_checked box17503_6_gram676_checked

private def box17503_6_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram673_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a251a94121a0a310a21091a851a8a198a981a081))).map Grid.toRows)
private def box17503_6_gram677_run0 : Option (Grid 11) := box17503_6_gram677_run0Rows.map Grid.ofRows
private theorem box17503_6_gram677_run0_eq : (box17503_6_gram673_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a251a94121a0a310a21091a851a8a198a981a081)) = box17503_6_gram677_run0 := by decide +kernel

private def box17503_6_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram677_run0.bind (run row17503Orientation.signs 6 0x321021a932a882a5a251a941))).map Grid.toRows)
private def box17503_6_gram677_run8 : Option (Grid 11) := box17503_6_gram677_run8Rows.map Grid.ofRows
private theorem box17503_6_gram677_run8_eq : (box17503_6_gram677_run0.bind (run row17503Orientation.signs 6 0x321021a932a882a5a251a941)) = box17503_6_gram677_run8 := by decide +kernel

private theorem box17503_6_gram677_run : box17503_6_gram673_right.bind (run row17503Orientation.signs 14 0x321021a932a882a5a251a94121a0a310a21091a851a8a198a981a081) = box17503_6_gram677_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x321021a932a882a5a251a94121a0a310a21091a851a8a198a981a081 box17503_6_gram677_run0_eq (box17503_6_gram677_run8_eq)

def box17503_6_gram677 : Tree 11 := .close 14 0x321021a932a882a5a251a94121a0a310a21091a851a8a198a981a081
private theorem box17503_6_gram677_checked : box17503_6_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram673_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram677_run (by decide +kernel)

def box17503_6_gram673 : Tree 11 := .split 3 0x9031938191a8 1 8 (172583114980650) box17503_6_gram674 box17503_6_gram677
private theorem box17503_6_gram673_checked : box17503_6_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram672_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram673_run box17503_6_gram673_left_eq box17503_6_gram673_right_eq box17503_6_gram674_checked box17503_6_gram677_checked

private theorem box17503_6_gram678_run : box17503_6_gram672_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram672_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram672_right

private def box17503_6_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram672_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram678_left : Option (Grid 11) := box17503_6_gram678_leftRows.map Grid.ofRows
private theorem box17503_6_gram678_left_eq : splitChild? row17503Orientation.signs box17503_6_gram672_right 0 0 1 8 (172583114980650) false = box17503_6_gram678_left := by decide +kernel

private def box17503_6_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram672_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram678_right : Option (Grid 11) := box17503_6_gram678_rightRows.map Grid.ofRows
private theorem box17503_6_gram678_right_eq : splitChild? row17503Orientation.signs box17503_6_gram672_right 0 0 1 8 (172583114980650) true = box17503_6_gram678_right := by decide +kernel

private def box17503_6_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram678_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram679_run0 : Option (Grid 11) := box17503_6_gram679_run0Rows.map Grid.ofRows
private theorem box17503_6_gram679_run0_eq : (box17503_6_gram678_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram679_run0 := by decide +kernel

private theorem box17503_6_gram679_run : box17503_6_gram678_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram679_run0 :=
  box17503_6_gram679_run0_eq

private def box17503_6_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram679_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram679_left : Option (Grid 11) := box17503_6_gram679_leftRows.map Grid.ofRows
private theorem box17503_6_gram679_left_eq : splitChild? row17503Orientation.signs box17503_6_gram679_run0 0 0 1 10 (133628207861626) false = box17503_6_gram679_left := by decide +kernel

private def box17503_6_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram679_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram679_right : Option (Grid 11) := box17503_6_gram679_rightRows.map Grid.ofRows
private theorem box17503_6_gram679_right_eq : splitChild? row17503Orientation.signs box17503_6_gram679_run0 0 0 1 10 (133628207861626) true = box17503_6_gram679_right := by decide +kernel

private theorem box17503_6_gram680_run : box17503_6_gram679_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram679_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram679_left

private def box17503_6_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram679_left 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram680_left : Option (Grid 11) := box17503_6_gram680_leftRows.map Grid.ofRows
private theorem box17503_6_gram680_left_eq : splitChild? row17503Orientation.signs box17503_6_gram679_left 0 0 8 10 (-108188775249351) false = box17503_6_gram680_left := by decide +kernel

private def box17503_6_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram679_left 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram680_right : Option (Grid 11) := box17503_6_gram680_rightRows.map Grid.ofRows
private theorem box17503_6_gram680_right_eq : splitChild? row17503Orientation.signs box17503_6_gram679_left 0 0 8 10 (-108188775249351) true = box17503_6_gram680_right := by decide +kernel

private def box17503_6_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram680_left.bind (run row17503Orientation.signs 8 0x903175a154a19381503175a853a891a851a8a381))).map Grid.toRows)
private def box17503_6_gram681_run0 : Option (Grid 11) := box17503_6_gram681_run0Rows.map Grid.ofRows
private theorem box17503_6_gram681_run0_eq : (box17503_6_gram680_left.bind (run row17503Orientation.signs 8 0x903175a154a19381503175a853a891a851a8a381)) = box17503_6_gram681_run0 := by decide +kernel

private def box17503_6_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram681_run0.bind (run row17503Orientation.signs 2 0x903175a1))).map Grid.toRows)
private def box17503_6_gram681_run8 : Option (Grid 11) := box17503_6_gram681_run8Rows.map Grid.ofRows
private theorem box17503_6_gram681_run8_eq : (box17503_6_gram681_run0.bind (run row17503Orientation.signs 2 0x903175a1)) = box17503_6_gram681_run8 := by decide +kernel

private theorem box17503_6_gram681_run : box17503_6_gram680_left.bind (run row17503Orientation.signs 10 0x903175a154a19381503175a853a891a851a8a381) = box17503_6_gram681_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x903175a154a19381503175a853a891a851a8a381 box17503_6_gram681_run0_eq (box17503_6_gram681_run8_eq)

private def box17503_6_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram681_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram681_left : Option (Grid 11) := box17503_6_gram681_leftRows.map Grid.ofRows
private theorem box17503_6_gram681_left_eq : splitChild? row17503Orientation.signs box17503_6_gram681_run8 0 0 1 8 (160261277774816) false = box17503_6_gram681_left := by decide +kernel

private def box17503_6_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram681_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram681_right : Option (Grid 11) := box17503_6_gram681_rightRows.map Grid.ofRows
private theorem box17503_6_gram681_right_eq : splitChild? row17503Orientation.signs box17503_6_gram681_run8 0 0 1 8 (160261277774816) true = box17503_6_gram681_right := by decide +kernel

private def box17503_6_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram681_left.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a191a85198a985954374a143814081745153a851a8718387a184a1a38193818031))).map Grid.toRows)
private def box17503_6_gram682_run0 : Option (Grid 11) := box17503_6_gram682_run0Rows.map Grid.ofRows
private theorem box17503_6_gram682_run0_eq : (box17503_6_gram681_left.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a191a85198a985954374a143814081745153a851a8718387a184a1a38193818031)) = box17503_6_gram682_run0 := by decide +kernel

private def box17503_6_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram682_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a191a85198a985954374a1438140817451))).map Grid.toRows)
private def box17503_6_gram682_run8 : Option (Grid 11) := box17503_6_gram682_run8Rows.map Grid.ofRows
private theorem box17503_6_gram682_run8_eq : (box17503_6_gram682_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a191a85198a985954374a1438140817451)) = box17503_6_gram682_run8 := by decide +kernel

private def box17503_6_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram682_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a1))).map Grid.toRows)
private def box17503_6_gram682_run16 : Option (Grid 11) := box17503_6_gram682_run16Rows.map Grid.ofRows
private theorem box17503_6_gram682_run16_eq : (box17503_6_gram682_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a1)) = box17503_6_gram682_run16 := by decide +kernel

private def box17503_6_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram682_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251))).map Grid.toRows)
private def box17503_6_gram682_run24 : Option (Grid 11) := box17503_6_gram682_run24Rows.map Grid.ofRows
private theorem box17503_6_gram682_run24_eq : (box17503_6_gram682_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251)) = box17503_6_gram682_run24 := by decide +kernel

private def box17503_6_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram682_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a99276427632959052725121507296927695435043))).map Grid.toRows)
private def box17503_6_gram682_run32 : Option (Grid 11) := box17503_6_gram682_run32Rows.map Grid.ofRows
private theorem box17503_6_gram682_run32_eq : (box17503_6_gram682_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a99276427632959052725121507296927695435043)) = box17503_6_gram682_run32 := by decide +kernel

private def box17503_6_gram682_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram682_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a992764276))).map Grid.toRows)
private def box17503_6_gram682_run40 : Option (Grid 11) := box17503_6_gram682_run40Rows.map Grid.ofRows
private theorem box17503_6_gram682_run40_eq : (box17503_6_gram682_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a94193218490329091802130321021a992764276)) = box17503_6_gram682_run40 := by decide +kernel

private def box17503_6_gram682_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram682_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a9419321))).map Grid.toRows)
private def box17503_6_gram682_run48 : Option (Grid 11) := box17503_6_gram682_run48Rows.map Grid.ofRows
private theorem box17503_6_gram682_run48_eq : (box17503_6_gram682_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a9419321)) = box17503_6_gram682_run48 := by decide +kernel

private def box17503_6_gram682_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram682_run48.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_6_gram682_run56 : Option (Grid 11) := box17503_6_gram682_run56Rows.map Grid.ofRows
private theorem box17503_6_gram682_run56_eq : (box17503_6_gram682_run48.bind (run row17503Orientation.signs 1 0x9432)) = box17503_6_gram682_run56 := by decide +kernel

private theorem box17503_6_gram682_run : box17503_6_gram681_left.bind (run row17503Orientation.signs 57 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a191a85198a985954374a143814081745153a851a8718387a184a1a38193818031) = box17503_6_gram682_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a191a85198a985954374a143814081745153a851a8718387a184a1a38193818031 box17503_6_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a191a85198a985954374a1438140817451 box17503_6_gram682_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a1 box17503_6_gram682_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251 box17503_6_gram682_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x943292a142a1a2914381a2514251a94193218490329091802130321021a99276427632959052725121507296927695435043 box17503_6_gram682_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x943292a142a1a2914381a2514251a94193218490329091802130321021a992764276 box17503_6_gram682_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x943292a142a1a2914381a2514251a9419321 box17503_6_gram682_run48_eq (box17503_6_gram682_run56_eq)))))))

def box17503_6_gram682 : Tree 11 := .close 57 0x943292a142a1a2914381a2514251a94193218490329091802130321021a9927642763295905272512150729692769543504397a175a154a192a193819081a2517251a9412150519891a49543504375a154a191a85198a985954374a143814081745153a851a8718387a184a1a38193818031
private theorem box17503_6_gram682_checked : box17503_6_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram682_run (by decide +kernel)

private def box17503_6_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram681_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198a985954354a193814381a94153a891a851a850a8718387a1a381a08184318031))).map Grid.toRows)
private def box17503_6_gram683_run0 : Option (Grid 11) := box17503_6_gram683_run0Rows.map Grid.ofRows
private theorem box17503_6_gram683_run0_eq : (box17503_6_gram681_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198a985954354a193814381a94153a891a851a850a8718387a1a381a08184318031)) = box17503_6_gram683_run0 := by decide +kernel

private def box17503_6_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram683_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198a985954354a193814381a94153a891a8))).map Grid.toRows)
private def box17503_6_gram683_run8 : Option (Grid 11) := box17503_6_gram683_run8Rows.map Grid.ofRows
private theorem box17503_6_gram683_run8_eq : (box17503_6_gram683_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198a985954354a193814381a94153a891a8)) = box17503_6_gram683_run8 := by decide +kernel

private def box17503_6_gram683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram683_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198))).map Grid.toRows)
private def box17503_6_gram683_run16 : Option (Grid 11) := box17503_6_gram683_run16Rows.map Grid.ofRows
private theorem box17503_6_gram683_run16_eq : (box17503_6_gram683_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198)) = box17503_6_gram683_run16 := by decide +kernel

private def box17503_6_gram683_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram683_run16.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251213032105198329591a4))).map Grid.toRows)
private def box17503_6_gram683_run24 : Option (Grid 11) := box17503_6_gram683_run24Rows.map Grid.ofRows
private theorem box17503_6_gram683_run24_eq : (box17503_6_gram683_run16.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251213032105198329591a4)) = box17503_6_gram683_run24 := by decide +kernel

private def box17503_6_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram683_run24.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_6_gram683_run32 : Option (Grid 11) := box17503_6_gram683_run32Rows.map Grid.ofRows
private theorem box17503_6_gram683_run32_eq : (box17503_6_gram683_run24.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_6_gram683_run32 := by decide +kernel

private theorem box17503_6_gram683_run : box17503_6_gram681_right.bind (run row17503Orientation.signs 34 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198a985954354a193814381a94153a891a851a850a8718387a1a381a08184318031) = box17503_6_gram683_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198a985954354a193814381a94153a891a851a850a8718387a1a381a08184318031 box17503_6_gram683_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198a985954354a193814381a94153a891a8 box17503_6_gram683_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198 box17503_6_gram683_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a1a2517251213032105198329591a4 box17503_6_gram683_run24_eq (box17503_6_gram683_run32_eq))))

def box17503_6_gram683 : Tree 11 := .close 34 0x927697a192a1a2517251213032105198329591a475a192a19381a251215095a891a85198a985954354a193814381a94153a891a851a850a8718387a1a381a08184318031
private theorem box17503_6_gram683_checked : box17503_6_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram681_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram683_run (by decide +kernel)

def box17503_6_gram681 : Tree 11 := .split 10 0x903175a154a19381503175a853a891a851a8a381 1 8 (160261277774816) box17503_6_gram682 box17503_6_gram683
private theorem box17503_6_gram681_checked : box17503_6_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram681_run box17503_6_gram681_left_eq box17503_6_gram681_right_eq box17503_6_gram682_checked box17503_6_gram683_checked

private theorem box17503_6_gram684_run : box17503_6_gram680_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram680_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram680_right

private def box17503_6_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram680_right 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram684_left : Option (Grid 11) := box17503_6_gram684_leftRows.map Grid.ofRows
private theorem box17503_6_gram684_left_eq : splitChild? row17503Orientation.signs box17503_6_gram680_right 0 0 1 8 (160261277774816) false = box17503_6_gram684_left := by decide +kernel

private def box17503_6_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram680_right 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram684_right : Option (Grid 11) := box17503_6_gram684_rightRows.map Grid.ofRows
private theorem box17503_6_gram684_right_eq : splitChild? row17503Orientation.signs box17503_6_gram680_right 0 0 1 8 (160261277774816) true = box17503_6_gram684_right := by decide +kernel

private def box17503_6_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram684_left.bind (run row17503Orientation.signs 8 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a021a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram685_run0 : Option (Grid 11) := box17503_6_gram685_run0Rows.map Grid.ofRows
private theorem box17503_6_gram685_run0_eq : (box17503_6_gram684_left.bind (run row17503Orientation.signs 8 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a021a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031)) = box17503_6_gram685_run0 := by decide +kernel

private def box17503_6_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram685_run0.bind (run row17503Orientation.signs 8 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a021a091a8a985954354a14381a2512150))).map Grid.toRows)
private def box17503_6_gram685_run8 : Option (Grid 11) := box17503_6_gram685_run8Rows.map Grid.ofRows
private theorem box17503_6_gram685_run8_eq : (box17503_6_gram685_run0.bind (run row17503Orientation.signs 8 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a021a091a8a985954354a14381a2512150)) = box17503_6_gram685_run8 := by decide +kernel

private def box17503_6_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram685_run8.bind (run row17503Orientation.signs 8 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a0))).map Grid.toRows)
private def box17503_6_gram685_run16 : Option (Grid 11) := box17503_6_gram685_run16Rows.map Grid.ofRows
private theorem box17503_6_gram685_run16_eq : (box17503_6_gram685_run8.bind (run row17503Orientation.signs 8 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a0)) = box17503_6_gram685_run16 := by decide +kernel

private def box17503_6_gram685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram685_run16.bind (run row17503Orientation.signs 6 0x953292a1938121a0a2103210))).map Grid.toRows)
private def box17503_6_gram685_run24 : Option (Grid 11) := box17503_6_gram685_run24Rows.map Grid.ofRows
private theorem box17503_6_gram685_run24_eq : (box17503_6_gram685_run16.bind (run row17503Orientation.signs 6 0x953292a1938121a0a2103210)) = box17503_6_gram685_run24 := by decide +kernel

private theorem box17503_6_gram685_run : box17503_6_gram684_left.bind (run row17503Orientation.signs 30 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a021a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031) = box17503_6_gram685_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a021a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031 box17503_6_gram685_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a021a091a8a985954354a14381a2512150 box17503_6_gram685_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a0 box17503_6_gram685_run16_eq (box17503_6_gram685_run24_eq)))

def box17503_6_gram685 : Tree 11 := .close 30 0x953292a1938121a0a210321021a9a285928591a4a9439543938182a021a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031
private theorem box17503_6_gram685_checked : box17503_6_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram684_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram685_run (by decide +kernel)

private def box17503_6_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram684_right.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a891a85198a985954354a1938143814081a94153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_6_gram686_run0 : Option (Grid 11) := box17503_6_gram686_run0Rows.map Grid.ofRows
private theorem box17503_6_gram686_run0_eq : (box17503_6_gram684_right.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a891a85198a985954354a1938143814081a94153a891a851a884a1a38184318031)) = box17503_6_gram686_run0 := by decide +kernel

private def box17503_6_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram686_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a891a85198a985954354a1938143814081))).map Grid.toRows)
private def box17503_6_gram686_run8 : Option (Grid 11) := box17503_6_gram686_run8Rows.map Grid.ofRows
private theorem box17503_6_gram686_run8_eq : (box17503_6_gram686_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a891a85198a985954354a1938143814081)) = box17503_6_gram686_run8 := by decide +kernel

private def box17503_6_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram686_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a8))).map Grid.toRows)
private def box17503_6_gram686_run16 : Option (Grid 11) := box17503_6_gram686_run16Rows.map Grid.ofRows
private theorem box17503_6_gram686_run16_eq : (box17503_6_gram686_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a8)) = box17503_6_gram686_run16 := by decide +kernel

private def box17503_6_gram686_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram686_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031))).map Grid.toRows)
private def box17503_6_gram686_run24 : Option (Grid 11) := box17503_6_gram686_run24Rows.map Grid.ofRows
private theorem box17503_6_gram686_run24_eq : (box17503_6_gram686_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031)) = box17503_6_gram686_run24 := by decide +kernel

private def box17503_6_gram686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram686_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a85198954350439052))).map Grid.toRows)
private def box17503_6_gram686_run32 : Option (Grid 11) := box17503_6_gram686_run32Rows.map Grid.ofRows
private theorem box17503_6_gram686_run32_eq : (box17503_6_gram686_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a85198954350439052)) = box17503_6_gram686_run32 := by decide +kernel

private def box17503_6_gram686_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram686_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251))).map Grid.toRows)
private def box17503_6_gram686_run40 : Option (Grid 11) := box17503_6_gram686_run40Rows.map Grid.ofRows
private theorem box17503_6_gram686_run40_eq : (box17503_6_gram686_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a99276905292a193819081a2517251)) = box17503_6_gram686_run40 := by decide +kernel

private def box17503_6_gram686_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram686_run40.bind (run row17503Orientation.signs 6 0xa941a92191802130321032a9))).map Grid.toRows)
private def box17503_6_gram686_run48 : Option (Grid 11) := box17503_6_gram686_run48Rows.map Grid.ofRows
private theorem box17503_6_gram686_run48_eq : (box17503_6_gram686_run40.bind (run row17503Orientation.signs 6 0xa941a92191802130321032a9)) = box17503_6_gram686_run48 := by decide +kernel

private theorem box17503_6_gram686_run : box17503_6_gram684_right.bind (run row17503Orientation.signs 54 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a891a85198a985954354a1938143814081a94153a891a851a884a1a38184318031) = box17503_6_gram686_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a891a85198a985954354a1938143814081a94153a891a851a884a1a38184318031 box17503_6_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a891a85198a985954354a1938143814081 box17503_6_gram686_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a8 box17503_6_gram686_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031 box17503_6_gram686_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a85198954350439052 box17503_6_gram686_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a92191802130321032a921a99276905292a193819081a2517251 box17503_6_gram686_run40_eq (box17503_6_gram686_run48_eq))))))

def box17503_6_gram686 : Tree 11 := .close 54 0xa941a92191802130321032a921a99276905292a193819081a2517251a9419180215095a8519895435043905297a175a154a192a19381a251a9419031215095a8519891a4504354a1a94195a891a85198a985954354a1938143814081a94153a891a851a884a1a38184318031
private theorem box17503_6_gram686_checked : box17503_6_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram684_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram686_run (by decide +kernel)

def box17503_6_gram684 : Tree 11 := .split 0 0x0 1 8 (160261277774816) box17503_6_gram685 box17503_6_gram686
private theorem box17503_6_gram684_checked : box17503_6_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram680_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram684_run box17503_6_gram684_left_eq box17503_6_gram684_right_eq box17503_6_gram685_checked box17503_6_gram686_checked

def box17503_6_gram680 : Tree 11 := .split 0 0x0 8 10 (-108188775249351) box17503_6_gram681 box17503_6_gram684
private theorem box17503_6_gram680_checked : box17503_6_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram679_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram680_run box17503_6_gram680_left_eq box17503_6_gram680_right_eq box17503_6_gram681_checked box17503_6_gram684_checked

private def box17503_6_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram679_right.bind (run row17503Orientation.signs 8 0x504354a153a851984381a37191a891a451a484a140a1a081))).map Grid.toRows)
private def box17503_6_gram687_run0 : Option (Grid 11) := box17503_6_gram687_run0Rows.map Grid.ofRows
private theorem box17503_6_gram687_run0_eq : (box17503_6_gram679_right.bind (run row17503Orientation.signs 8 0x504354a153a851984381a37191a891a451a484a140a1a081)) = box17503_6_gram687_run0 := by decide +kernel

private def box17503_6_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram687_run0.bind (run row17503Orientation.signs 4 0x504354a153a85198))).map Grid.toRows)
private def box17503_6_gram687_run8 : Option (Grid 11) := box17503_6_gram687_run8Rows.map Grid.ofRows
private theorem box17503_6_gram687_run8_eq : (box17503_6_gram687_run0.bind (run row17503Orientation.signs 4 0x504354a153a85198)) = box17503_6_gram687_run8 := by decide +kernel

private theorem box17503_6_gram687_run : box17503_6_gram679_right.bind (run row17503Orientation.signs 12 0x504354a153a851984381a37191a891a451a484a140a1a081) = box17503_6_gram687_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504354a153a851984381a37191a891a451a484a140a1a081 box17503_6_gram687_run0_eq (box17503_6_gram687_run8_eq)

private def box17503_6_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram687_run8 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram687_left : Option (Grid 11) := box17503_6_gram687_leftRows.map Grid.ofRows
private theorem box17503_6_gram687_left_eq : splitChild? row17503Orientation.signs box17503_6_gram687_run8 0 0 8 10 (-108188775249351) false = box17503_6_gram687_left := by decide +kernel

private def box17503_6_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram687_run8 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram687_right : Option (Grid 11) := box17503_6_gram687_rightRows.map Grid.ofRows
private theorem box17503_6_gram687_right_eq : splitChild? row17503Orientation.signs box17503_6_gram687_run8 0 0 8 10 (-108188775249351) true = box17503_6_gram687_right := by decide +kernel

private def box17503_6_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram687_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130329597a175a192a19381a251519891a495a853a8a985954354a193814381a371a94153a891a851a8718387a184a1))).map Grid.toRows)
private def box17503_6_gram688_run0 : Option (Grid 11) := box17503_6_gram688_run0Rows.map Grid.ofRows
private theorem box17503_6_gram688_run0_eq : (box17503_6_gram687_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130329597a175a192a19381a251519891a495a853a8a985954354a193814381a371a94153a891a851a8718387a184a1)) = box17503_6_gram688_run0 := by decide +kernel

private def box17503_6_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram688_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130329597a175a192a19381a251519891a495a853a8a985954354a193814381))).map Grid.toRows)
private def box17503_6_gram688_run8 : Option (Grid 11) := box17503_6_gram688_run8Rows.map Grid.ofRows
private theorem box17503_6_gram688_run8_eq : (box17503_6_gram688_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130329597a175a192a19381a251519891a495a853a8a985954354a193814381)) = box17503_6_gram688_run8 := by decide +kernel

private def box17503_6_gram688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram688_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130329597a175a192a19381a2515198))).map Grid.toRows)
private def box17503_6_gram688_run16 : Option (Grid 11) := box17503_6_gram688_run16Rows.map Grid.ofRows
private theorem box17503_6_gram688_run16_eq : (box17503_6_gram688_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130329597a175a192a19381a2515198)) = box17503_6_gram688_run16 := by decide +kernel

private def box17503_6_gram688_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram688_run16.bind (run row17503Orientation.signs 6 0x321032a921a99276a2517251))).map Grid.toRows)
private def box17503_6_gram688_run24 : Option (Grid 11) := box17503_6_gram688_run24Rows.map Grid.ofRows
private theorem box17503_6_gram688_run24_eq : (box17503_6_gram688_run16.bind (run row17503Orientation.signs 6 0x321032a921a99276a2517251)) = box17503_6_gram688_run24 := by decide +kernel

private theorem box17503_6_gram688_run : box17503_6_gram687_left.bind (run row17503Orientation.signs 30 0x321032a921a99276a25172512130329597a175a192a19381a251519891a495a853a8a985954354a193814381a371a94153a891a851a8718387a184a1) = box17503_6_gram688_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a921a99276a25172512130329597a175a192a19381a251519891a495a853a8a985954354a193814381a371a94153a891a851a8718387a184a1 box17503_6_gram688_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a99276a25172512130329597a175a192a19381a251519891a495a853a8a985954354a193814381 box17503_6_gram688_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a99276a25172512130329597a175a192a19381a2515198 box17503_6_gram688_run16_eq (box17503_6_gram688_run24_eq)))

def box17503_6_gram688 : Tree 11 := .close 30 0x321032a921a99276a25172512130329597a175a192a19381a251519891a495a853a8a985954354a193814381a371a94153a891a851a8718387a184a1
private theorem box17503_6_gram688_checked : box17503_6_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram687_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram688_run (by decide +kernel)

private def box17503_6_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram687_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a85198a3919381a94195a891a4a94191a8a98595a8954354a19381a94151a850a8))).map Grid.toRows)
private def box17503_6_gram689_run0 : Option (Grid 11) := box17503_6_gram689_run0Rows.map Grid.ofRows
private theorem box17503_6_gram689_run0_eq : (box17503_6_gram687_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a85198a3919381a94195a891a4a94191a8a98595a8954354a19381a94151a850a8)) = box17503_6_gram689_run0 := by decide +kernel

private def box17503_6_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram689_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a85198a3919381a94195a891a4a94191a8))).map Grid.toRows)
private def box17503_6_gram689_run8 : Option (Grid 11) := box17503_6_gram689_run8Rows.map Grid.ofRows
private theorem box17503_6_gram689_run8_eq : (box17503_6_gram689_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a85198a3919381a94195a891a4a94191a8)) = box17503_6_gram689_run8 := by decide +kernel

private def box17503_6_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram689_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a8))).map Grid.toRows)
private def box17503_6_gram689_run16 : Option (Grid 11) := box17503_6_gram689_run16Rows.map Grid.ofRows
private theorem box17503_6_gram689_run16_eq : (box17503_6_gram689_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a8)) = box17503_6_gram689_run16 := by decide +kernel

private def box17503_6_gram689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram689_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a9419180213051985098))).map Grid.toRows)
private def box17503_6_gram689_run24 : Option (Grid 11) := box17503_6_gram689_run24Rows.map Grid.ofRows
private theorem box17503_6_gram689_run24_eq : (box17503_6_gram689_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a9419180213051985098)) = box17503_6_gram689_run24 := by decide +kernel

private def box17503_6_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram689_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a2859052))).map Grid.toRows)
private def box17503_6_gram689_run32 : Option (Grid 11) := box17503_6_gram689_run32Rows.map Grid.ofRows
private theorem box17503_6_gram689_run32_eq : (box17503_6_gram689_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a2859052)) = box17503_6_gram689_run32 := by decide +kernel

private def box17503_6_gram689_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram689_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a94190319180))).map Grid.toRows)
private def box17503_6_gram689_run40 : Option (Grid 11) := box17503_6_gram689_run40Rows.map Grid.ofRows
private theorem box17503_6_gram689_run40_eq : (box17503_6_gram689_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a94190319180)) = box17503_6_gram689_run40 := by decide +kernel

private def box17503_6_gram689_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram689_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052))).map Grid.toRows)
private def box17503_6_gram689_run48 : Option (Grid 11) := box17503_6_gram689_run48Rows.map Grid.ofRows
private theorem box17503_6_gram689_run48_eq : (box17503_6_gram689_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052)) = box17503_6_gram689_run48 := by decide +kernel

private def box17503_6_gram689_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram689_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310))).map Grid.toRows)
private def box17503_6_gram689_run56 : Option (Grid 11) := box17503_6_gram689_run56Rows.map Grid.ofRows
private theorem box17503_6_gram689_run56_eq : (box17503_6_gram689_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a251a94192319130213061209310)) = box17503_6_gram689_run56 := by decide +kernel

private def box17503_6_gram689_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram689_run56.bind (run row17503Orientation.signs 2 0xa291a271))).map Grid.toRows)
private def box17503_6_gram689_run64 : Option (Grid 11) := box17503_6_gram689_run64Rows.map Grid.ofRows
private theorem box17503_6_gram689_run64_eq : (box17503_6_gram689_run56.bind (run row17503Orientation.signs 2 0xa291a271)) = box17503_6_gram689_run64 := by decide +kernel

private theorem box17503_6_gram689_run : box17503_6_gram687_right.bind (run row17503Orientation.signs 66 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a85198a3919381a94195a891a4a94191a8a98595a8954354a19381a94151a850a8) = box17503_6_gram689_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a85198a3919381a94195a891a4a94191a8a98595a8954354a19381a94151a850a8 box17503_6_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a85198a3919381a94195a891a4a94191a8 box17503_6_gram689_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a8 box17503_6_gram689_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a9419180213051985098 box17503_6_gram689_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a2859052 box17503_6_gram689_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a94190319180 box17503_6_gram689_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052 box17503_6_gram689_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a2717261a251a94192319130213061209310 box17503_6_gram689_run56_eq (box17503_6_gram689_run64_eq))))))))

def box17503_6_gram689 : Tree 11 := .close 66 0xa291a2717261a251a94192319130213061209310321021a932a851987296829561949052605292a1a3919381a251a941903191802130321064a995a851983295a285905292a19381a251a941918021305198509882953295905292a1a251903195a853a85198a3919381a94195a891a4a94191a8a98595a8954354a19381a94151a850a8
private theorem box17503_6_gram689_checked : box17503_6_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram687_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram689_run (by decide +kernel)

def box17503_6_gram687 : Tree 11 := .split 12 0x504354a153a851984381a37191a891a451a484a140a1a081 8 10 (-108188775249351) box17503_6_gram688 box17503_6_gram689
private theorem box17503_6_gram687_checked : box17503_6_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram679_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram687_run box17503_6_gram687_left_eq box17503_6_gram687_right_eq box17503_6_gram688_checked box17503_6_gram689_checked

def box17503_6_gram679 : Tree 11 := .split 1 0x8031 1 10 (133628207861626) box17503_6_gram680 box17503_6_gram687
private theorem box17503_6_gram679_checked : box17503_6_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram678_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram679_run box17503_6_gram679_left_eq box17503_6_gram679_right_eq box17503_6_gram680_checked box17503_6_gram687_checked

private def box17503_6_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram678_right.bind (run row17503Orientation.signs 8 0x954354a1503153a8519893814381a31091a884a1a08184318031))).map Grid.toRows)
private def box17503_6_gram690_run0 : Option (Grid 11) := box17503_6_gram690_run0Rows.map Grid.ofRows
private theorem box17503_6_gram690_run0_eq : (box17503_6_gram678_right.bind (run row17503Orientation.signs 8 0x954354a1503153a8519893814381a31091a884a1a08184318031)) = box17503_6_gram690_run0 := by decide +kernel

private def box17503_6_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram690_run0.bind (run row17503Orientation.signs 5 0x954354a1503153a85198))).map Grid.toRows)
private def box17503_6_gram690_run8 : Option (Grid 11) := box17503_6_gram690_run8Rows.map Grid.ofRows
private theorem box17503_6_gram690_run8_eq : (box17503_6_gram690_run0.bind (run row17503Orientation.signs 5 0x954354a1503153a85198)) = box17503_6_gram690_run8 := by decide +kernel

private theorem box17503_6_gram690_run : box17503_6_gram678_right.bind (run row17503Orientation.signs 13 0x954354a1503153a8519893814381a31091a884a1a08184318031) = box17503_6_gram690_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x954354a1503153a8519893814381a31091a884a1a08184318031 box17503_6_gram690_run0_eq (box17503_6_gram690_run8_eq)

private def box17503_6_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram690_run8 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram690_left : Option (Grid 11) := box17503_6_gram690_leftRows.map Grid.ofRows
private theorem box17503_6_gram690_left_eq : splitChild? row17503Orientation.signs box17503_6_gram690_run8 0 0 1 10 (133628207861626) false = box17503_6_gram690_left := by decide +kernel

private def box17503_6_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram690_run8 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram690_right : Option (Grid 11) := box17503_6_gram690_rightRows.map Grid.ofRows
private theorem box17503_6_gram690_right_eq : splitChild? row17503Orientation.signs box17503_6_gram690_run8 0 0 1 10 (133628207861626) true = box17503_6_gram690_right := by decide +kernel

private def box17503_6_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram690_left.bind (run row17503Orientation.signs 2 0x95a8a941))).map Grid.toRows)
private def box17503_6_gram691_run0 : Option (Grid 11) := box17503_6_gram691_run0Rows.map Grid.ofRows
private theorem box17503_6_gram691_run0_eq : (box17503_6_gram690_left.bind (run row17503Orientation.signs 2 0x95a8a941)) = box17503_6_gram691_run0 := by decide +kernel

private theorem box17503_6_gram691_run : box17503_6_gram690_left.bind (run row17503Orientation.signs 2 0x95a8a941) = box17503_6_gram691_run0 :=
  box17503_6_gram691_run0_eq

private def box17503_6_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram691_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram691_left : Option (Grid 11) := box17503_6_gram691_leftRows.map Grid.ofRows
private theorem box17503_6_gram691_left_eq : splitChild? row17503Orientation.signs box17503_6_gram691_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram691_left := by decide +kernel

private def box17503_6_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram691_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram691_right : Option (Grid 11) := box17503_6_gram691_rightRows.map Grid.ofRows
private theorem box17503_6_gram691_right_eq : splitChild? row17503Orientation.signs box17503_6_gram691_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram691_right := by decide +kernel

private def box17503_6_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram691_left.bind (run row17503Orientation.signs 8 0x312021a932a8829592a1a251213095a832a8519882a591a4a941a310a21091a8a985a285a081))).map Grid.toRows)
private def box17503_6_gram692_run0 : Option (Grid 11) := box17503_6_gram692_run0Rows.map Grid.ofRows
private theorem box17503_6_gram692_run0_eq : (box17503_6_gram691_left.bind (run row17503Orientation.signs 8 0x312021a932a8829592a1a251213095a832a8519882a591a4a941a310a21091a8a985a285a081)) = box17503_6_gram692_run0 := by decide +kernel

private def box17503_6_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram692_run0.bind (run row17503Orientation.signs 8 0x312021a932a8829592a1a251213095a832a8519882a5))).map Grid.toRows)
private def box17503_6_gram692_run8 : Option (Grid 11) := box17503_6_gram692_run8Rows.map Grid.ofRows
private theorem box17503_6_gram692_run8_eq : (box17503_6_gram692_run0.bind (run row17503Orientation.signs 8 0x312021a932a8829592a1a251213095a832a8519882a5)) = box17503_6_gram692_run8 := by decide +kernel

private def box17503_6_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram692_run8.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_6_gram692_run16 : Option (Grid 11) := box17503_6_gram692_run16Rows.map Grid.ofRows
private theorem box17503_6_gram692_run16_eq : (box17503_6_gram692_run8.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_6_gram692_run16 := by decide +kernel

private theorem box17503_6_gram692_run : box17503_6_gram691_left.bind (run row17503Orientation.signs 19 0x312021a932a8829592a1a251213095a832a8519882a591a4a941a310a21091a8a985a285a081) = box17503_6_gram692_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312021a932a8829592a1a251213095a832a8519882a591a4a941a310a21091a8a985a285a081 box17503_6_gram692_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a8829592a1a251213095a832a8519882a5 box17503_6_gram692_run8_eq (box17503_6_gram692_run16_eq))

def box17503_6_gram692 : Tree 11 := .close 19 0x312021a932a8829592a1a251213095a832a8519882a591a4a941a310a21091a8a985a285a081
private theorem box17503_6_gram692_checked : box17503_6_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram691_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram692_run (by decide +kernel)

private def box17503_6_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram691_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251725121306120729632956194605297a175a192a19381a251903164a995a86598519891a4a94195a853a891a850a8a985))).map Grid.toRows)
private def box17503_6_gram693_run0 : Option (Grid 11) := box17503_6_gram693_run0Rows.map Grid.ofRows
private theorem box17503_6_gram693_run0_eq : (box17503_6_gram691_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251725121306120729632956194605297a175a192a19381a251903164a995a86598519891a4a94195a853a891a850a8a985)) = box17503_6_gram693_run0 := by decide +kernel

private def box17503_6_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram693_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251725121306120729632956194605297a175a192a19381a251903164a995a86598))).map Grid.toRows)
private def box17503_6_gram693_run8 : Option (Grid 11) := box17503_6_gram693_run8Rows.map Grid.ofRows
private theorem box17503_6_gram693_run8_eq : (box17503_6_gram693_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251725121306120729632956194605297a175a192a19381a251903164a995a86598)) = box17503_6_gram693_run8 := by decide +kernel

private def box17503_6_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram693_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251725121306120729632956194605297a1))).map Grid.toRows)
private def box17503_6_gram693_run16 : Option (Grid 11) := box17503_6_gram693_run16Rows.map Grid.ofRows
private theorem box17503_6_gram693_run16_eq : (box17503_6_gram693_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251725121306120729632956194605297a1)) = box17503_6_gram693_run16 := by decide +kernel

private def box17503_6_gram693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram693_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251))).map Grid.toRows)
private def box17503_6_gram693_run24 : Option (Grid 11) := box17503_6_gram693_run24Rows.map Grid.ofRows
private theorem box17503_6_gram693_run24_eq : (box17503_6_gram693_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251)) = box17503_6_gram693_run24 := by decide +kernel

private def box17503_6_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram693_run24.bind (run row17503Orientation.signs 2 0x90767093))).map Grid.toRows)
private def box17503_6_gram693_run32 : Option (Grid 11) := box17503_6_gram693_run32Rows.map Grid.ofRows
private theorem box17503_6_gram693_run32_eq : (box17503_6_gram693_run24.bind (run row17503Orientation.signs 2 0x90767093)) = box17503_6_gram693_run32 := by decide +kernel

private theorem box17503_6_gram693_run : box17503_6_gram691_right.bind (run row17503Orientation.signs 34 0x90767093609297629052605292a165717261a251725121306120729632956194605297a175a192a19381a251903164a995a86598519891a4a94195a853a891a850a8a985) = box17503_6_gram693_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90767093609297629052605292a165717261a251725121306120729632956194605297a175a192a19381a251903164a995a86598519891a4a94195a853a891a850a8a985 box17503_6_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90767093609297629052605292a165717261a251725121306120729632956194605297a175a192a19381a251903164a995a86598 box17503_6_gram693_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90767093609297629052605292a165717261a251725121306120729632956194605297a1 box17503_6_gram693_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90767093609297629052605292a165717261a251 box17503_6_gram693_run24_eq (box17503_6_gram693_run32_eq))))

def box17503_6_gram693 : Tree 11 := .close 34 0x90767093609297629052605292a165717261a251725121306120729632956194605297a175a192a19381a251903164a995a86598519891a4a94195a853a891a850a8a985
private theorem box17503_6_gram693_checked : box17503_6_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram691_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram693_run (by decide +kernel)

def box17503_6_gram691 : Tree 11 := .split 2 0x95a8a941 8 10 (-108188775249351) box17503_6_gram692 box17503_6_gram693
private theorem box17503_6_gram691_checked : box17503_6_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram690_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram691_run box17503_6_gram691_left_eq box17503_6_gram691_right_eq box17503_6_gram692_checked box17503_6_gram693_checked

private def box17503_6_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram690_right.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a961a995a853a8519875a19381a941a31095a875a891a850a891a451a4a081a941))).map Grid.toRows)
private def box17503_6_gram694_run0 : Option (Grid 11) := box17503_6_gram694_run0Rows.map Grid.ofRows
private theorem box17503_6_gram694_run0_eq : (box17503_6_gram690_right.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a961a995a853a8519875a19381a941a31095a875a891a850a891a451a4a081a941)) = box17503_6_gram694_run0 := by decide +kernel

private def box17503_6_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram694_run0.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a961a995a853a8519875a19381a941a310))).map Grid.toRows)
private def box17503_6_gram694_run8 : Option (Grid 11) := box17503_6_gram694_run8Rows.map Grid.ofRows
private theorem box17503_6_gram694_run8_eq : (box17503_6_gram694_run0.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a961a995a853a8519875a19381a941a310)) = box17503_6_gram694_run8 := by decide +kernel

private def box17503_6_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram694_run8.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a9))).map Grid.toRows)
private def box17503_6_gram694_run16 : Option (Grid 11) := box17503_6_gram694_run16Rows.map Grid.ofRows
private theorem box17503_6_gram694_run16_eq : (box17503_6_gram694_run8.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a9)) = box17503_6_gram694_run16 := by decide +kernel

private def box17503_6_gram694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram694_run16.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a251725182316521502121303210659851988295))).map Grid.toRows)
private def box17503_6_gram694_run24 : Option (Grid 11) := box17503_6_gram694_run24Rows.map Grid.ofRows
private theorem box17503_6_gram694_run24_eq : (box17503_6_gram694_run16.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a251725182316521502121303210659851988295)) = box17503_6_gram694_run24 := by decide +kernel

private def box17503_6_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram694_run24.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251))).map Grid.toRows)
private def box17503_6_gram694_run32 : Option (Grid 11) := box17503_6_gram694_run32Rows.map Grid.ofRows
private theorem box17503_6_gram694_run32_eq : (box17503_6_gram694_run24.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251)) = box17503_6_gram694_run32 := by decide +kernel

private def box17503_6_gram694_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram694_run32.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a1))).map Grid.toRows)
private def box17503_6_gram694_run40 : Option (Grid 11) := box17503_6_gram694_run40Rows.map Grid.ofRows
private theorem box17503_6_gram694_run40_eq : (box17503_6_gram694_run32.bind (run row17503Orientation.signs 8 0x107661946073706364537092609260826072976261529052605286a154a1)) = box17503_6_gram694_run40 := by decide +kernel

private def box17503_6_gram694_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram694_run40.bind (run row17503Orientation.signs 7 0x1076619460737063645370926092))).map Grid.toRows)
private def box17503_6_gram694_run48 : Option (Grid 11) := box17503_6_gram694_run48Rows.map Grid.ofRows
private theorem box17503_6_gram694_run48_eq : (box17503_6_gram694_run40.bind (run row17503Orientation.signs 7 0x1076619460737063645370926092)) = box17503_6_gram694_run48 := by decide +kernel

private theorem box17503_6_gram694_run : box17503_6_gram690_right.bind (run row17503Orientation.signs 55 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a961a995a853a8519875a19381a941a31095a875a891a850a891a451a4a081a941) = box17503_6_gram694_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a961a995a853a8519875a19381a941a31095a875a891a850a891a451a4a081a941 box17503_6_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a961a995a853a8519875a19381a941a310 box17503_6_gram694_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a9 box17503_6_gram694_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a251725182316521502121303210659851988295 box17503_6_gram694_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251 box17503_6_gram694_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x107661946073706364537092609260826072976261529052605286a154a1 box17503_6_gram694_run40_eq (box17503_6_gram694_run48_eq))))))

def box17503_6_gram694 : Tree 11 := .close 55 0x107661946073706364537092609260826072976261529052605286a154a192a1a2717261a65163514351a2517251823165215021213032106598519882953295619492a3a25190315031215064a961a995a853a8519875a19381a941a31095a875a891a850a891a451a4a081a941
private theorem box17503_6_gram694_checked : box17503_6_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram690_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram694_run (by decide +kernel)

def box17503_6_gram690 : Tree 11 := .split 13 0x954354a1503153a8519893814381a31091a884a1a08184318031 1 10 (133628207861626) box17503_6_gram691 box17503_6_gram694
private theorem box17503_6_gram690_checked : box17503_6_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram678_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram690_run box17503_6_gram690_left_eq box17503_6_gram690_right_eq box17503_6_gram691_checked box17503_6_gram694_checked

def box17503_6_gram678 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram679 box17503_6_gram690
private theorem box17503_6_gram678_checked : box17503_6_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram672_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram678_run box17503_6_gram678_left_eq box17503_6_gram678_right_eq box17503_6_gram679_checked box17503_6_gram690_checked

def box17503_6_gram672 : Tree 11 := .split 2 0x91a451a4 8 10 (-120908491555489) box17503_6_gram673 box17503_6_gram678
theorem box17503_6_gram672_checked : box17503_6_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram616_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram672_run box17503_6_gram672_left_eq box17503_6_gram672_right_eq box17503_6_gram673_checked box17503_6_gram678_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
