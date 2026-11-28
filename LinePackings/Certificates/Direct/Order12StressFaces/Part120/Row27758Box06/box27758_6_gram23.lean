module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.Bounds

/-! # Gram checks for row 27758 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_6_gram23_run : box27758_6_gram22_left.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram22_left :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram22_left

private def box27758_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram22_left 0 0 4 6 (-69984104083916) false).map Grid.toRows)
private def box27758_6_gram23_left : Option (Grid 12) := box27758_6_gram23_leftRows.map Grid.ofRows
private theorem box27758_6_gram23_left_eq : splitChild? row27758Orientation.signs box27758_6_gram22_left 0 0 4 6 (-69984104083916) false = box27758_6_gram23_left := by decide +kernel

private def box27758_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram22_left 0 0 4 6 (-69984104083916) true).map Grid.toRows)
private def box27758_6_gram23_right : Option (Grid 12) := box27758_6_gram23_rightRows.map Grid.ofRows
private theorem box27758_6_gram23_right_eq : splitChild? row27758Orientation.signs box27758_6_gram22_left 0 0 4 6 (-69984104083916) true = box27758_6_gram23_right := by decide +kernel

private theorem box27758_6_gram24_run : box27758_6_gram23_left.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram23_left :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram23_left

private def box27758_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram23_left 0 0 1 9 (88954335142914) false).map Grid.toRows)
private def box27758_6_gram24_left : Option (Grid 12) := box27758_6_gram24_leftRows.map Grid.ofRows
private theorem box27758_6_gram24_left_eq : splitChild? row27758Orientation.signs box27758_6_gram23_left 0 0 1 9 (88954335142914) false = box27758_6_gram24_left := by decide +kernel

private def box27758_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram23_left 0 0 1 9 (88954335142914) true).map Grid.toRows)
private def box27758_6_gram24_right : Option (Grid 12) := box27758_6_gram24_rightRows.map Grid.ofRows
private theorem box27758_6_gram24_right_eq : splitChild? row27758Orientation.signs box27758_6_gram23_left 0 0 1 9 (88954335142914) true = box27758_6_gram24_right := by decide +kernel

private def box27758_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram24_left.bind (run row27758Orientation.signs 11 0x60949053607253414031769470547591439150919741))).map Grid.toRows)
private def box27758_6_gram25_run0 : Option (Grid 12) := box27758_6_gram25_run0Rows.map Grid.ofRows
private theorem box27758_6_gram25_run0_eq : (box27758_6_gram24_left.bind (run row27758Orientation.signs 11 0x60949053607253414031769470547591439150919741)) = box27758_6_gram25_run0 := by decide +kernel

private theorem box27758_6_gram25_run : box27758_6_gram24_left.bind (run row27758Orientation.signs 11 0x60949053607253414031769470547591439150919741) = box27758_6_gram25_run0 :=
  box27758_6_gram25_run0_eq

def box27758_6_gram25 : Tree 12 := .close 11 0x60949053607253414031769470547591439150919741
private theorem box27758_6_gram25_checked : box27758_6_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram25_run (by decide +kernel)

private def box27758_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram24_right.bind (run row27758Orientation.signs 3 0x403181934391))).map Grid.toRows)
private def box27758_6_gram26_run0 : Option (Grid 12) := box27758_6_gram26_run0Rows.map Grid.ofRows
private theorem box27758_6_gram26_run0_eq : (box27758_6_gram24_right.bind (run row27758Orientation.signs 3 0x403181934391)) = box27758_6_gram26_run0 := by decide +kernel

private theorem box27758_6_gram26_run : box27758_6_gram24_right.bind (run row27758Orientation.signs 3 0x403181934391) = box27758_6_gram26_run0 :=
  box27758_6_gram26_run0_eq

private def box27758_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram26_run0 0 0 4 6 (-92715742484437) false).map Grid.toRows)
private def box27758_6_gram26_left : Option (Grid 12) := box27758_6_gram26_leftRows.map Grid.ofRows
private theorem box27758_6_gram26_left_eq : splitChild? row27758Orientation.signs box27758_6_gram26_run0 0 0 4 6 (-92715742484437) false = box27758_6_gram26_left := by decide +kernel

private def box27758_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram26_run0 0 0 4 6 (-92715742484437) true).map Grid.toRows)
private def box27758_6_gram26_right : Option (Grid 12) := box27758_6_gram26_rightRows.map Grid.ofRows
private theorem box27758_6_gram26_right_eq : splitChild? row27758Orientation.signs box27758_6_gram26_run0 0 0 4 6 (-92715742484437) true = box27758_6_gram26_right := by decide +kernel

private def box27758_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram26_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_6_gram27_run0 : Option (Grid 12) := box27758_6_gram27_run0Rows.map Grid.ofRows
private theorem box27758_6_gram27_run0_eq : (box27758_6_gram26_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_6_gram27_run0 := by decide +kernel

private theorem box27758_6_gram27_run : box27758_6_gram26_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_6_gram27_run0 :=
  box27758_6_gram27_run0_eq

private def box27758_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram27_run0 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27758_6_gram27_left : Option (Grid 12) := box27758_6_gram27_leftRows.map Grid.ofRows
private theorem box27758_6_gram27_left_eq : splitChild? row27758Orientation.signs box27758_6_gram27_run0 0 0 1 9 (108524268366935) false = box27758_6_gram27_left := by decide +kernel

private def box27758_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram27_run0 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27758_6_gram27_right : Option (Grid 12) := box27758_6_gram27_rightRows.map Grid.ofRows
private theorem box27758_6_gram27_right_eq : splitChild? row27758Orientation.signs box27758_6_gram27_run0 0 0 1 9 (108524268366935) true = box27758_6_gram27_right := by decide +kernel

private def box27758_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram27_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591509197419541))).map Grid.toRows)
private def box27758_6_gram28_run0 : Option (Grid 12) := box27758_6_gram28_run0Rows.map Grid.ofRows
private theorem box27758_6_gram28_run0_eq : (box27758_6_gram27_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591509197419541)) = box27758_6_gram28_run0 := by decide +kernel

private theorem box27758_6_gram28_run : box27758_6_gram27_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591509197419541) = box27758_6_gram28_run0 :=
  box27758_6_gram28_run0_eq

def box27758_6_gram28 : Tree 12 := .close 9 0x706276946094705490537591509197419541
private theorem box27758_6_gram28_checked : box27758_6_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram28_run (by decide +kernel)

private def box27758_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram27_right.bind (run row27758Orientation.signs 32 0x976197417621216061979176217676947194619461749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054706275917620609497647054905370625341403176207094609470547591439150914091974195419031))).map Grid.toRows)
private def box27758_6_gram29_run0 : Option (Grid 12) := box27758_6_gram29_run0Rows.map Grid.ofRows
private theorem box27758_6_gram29_run0_eq : (box27758_6_gram27_right.bind (run row27758Orientation.signs 32 0x976197417621216061979176217676947194619461749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054706275917620609497647054905370625341403176207094609470547591439150914091974195419031)) = box27758_6_gram29_run0 := by decide +kernel

private def box27758_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram29_run0.bind (run row27758Orientation.signs 22 0x9761974176212160619791762176769471946194617497649741762071949764607270627620769460727062))).map Grid.toRows)
private def box27758_6_gram29_run32 : Option (Grid 12) := box27758_6_gram29_run32Rows.map Grid.ofRows
private theorem box27758_6_gram29_run32_eq : (box27758_6_gram29_run0.bind (run row27758Orientation.signs 22 0x9761974176212160619791762176769471946194617497649741762071949764607270627620769460727062)) = box27758_6_gram29_run32 := by decide +kernel

private theorem box27758_6_gram29_run : box27758_6_gram27_right.bind (run row27758Orientation.signs 54 0x976197417621216061979176217676947194619461749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054706275917620609497647054905370625341403176207094609470547591439150914091974195419031) = box27758_6_gram29_run32 :=
  run_from_eq row27758Orientation.signs 32 22 0x976197417621216061979176217676947194619461749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054706275917620609497647054905370625341403176207094609470547591439150914091974195419031 box27758_6_gram29_run0_eq (box27758_6_gram29_run32_eq)

def box27758_6_gram29 : Tree 12 := .close 54 0x976197417621216061979176217676947194619461749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054706275917620609497647054905370625341403176207094609470547591439150914091974195419031
private theorem box27758_6_gram29_checked : box27758_6_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram29_run (by decide +kernel)

def box27758_6_gram27 : Tree 12 := .split 1 0x9764 1 9 (108524268366935) box27758_6_gram28 box27758_6_gram29
private theorem box27758_6_gram27_checked : box27758_6_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram27_run box27758_6_gram27_left_eq box27758_6_gram27_right_eq box27758_6_gram28_checked box27758_6_gram29_checked

private theorem box27758_6_gram30_run : box27758_6_gram26_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram26_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram26_right

private def box27758_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram26_right 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27758_6_gram30_left : Option (Grid 12) := box27758_6_gram30_leftRows.map Grid.ofRows
private theorem box27758_6_gram30_left_eq : splitChild? row27758Orientation.signs box27758_6_gram26_right 0 0 1 9 (108524268366935) false = box27758_6_gram30_left := by decide +kernel

private def box27758_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram26_right 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27758_6_gram30_right : Option (Grid 12) := box27758_6_gram30_rightRows.map Grid.ofRows
private theorem box27758_6_gram30_right_eq : splitChild? row27758Orientation.signs box27758_6_gram26_right 0 0 1 9 (108524268366935) true = box27758_6_gram30_right := by decide +kernel

private def box27758_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram30_left.bind (run row27758Orientation.signs 32 0xa062a2818271a0618741849021608296a1656574617492538690526032506540762052636072706276945273974175413250321052a68695719460946574976473647054859390537591809152612160954065407620709460949764705490537591978153414031762061946094705481939053759143915091978197419541))).map Grid.toRows)
private def box27758_6_gram31_run0 : Option (Grid 12) := box27758_6_gram31_run0Rows.map Grid.ofRows
private theorem box27758_6_gram31_run0_eq : (box27758_6_gram30_left.bind (run row27758Orientation.signs 32 0xa062a2818271a0618741849021608296a1656574617492538690526032506540762052636072706276945273974175413250321052a68695719460946574976473647054859390537591809152612160954065407620709460949764705490537591978153414031762061946094705481939053759143915091978197419541)) = box27758_6_gram31_run0 := by decide +kernel

private def box27758_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram31_run0.bind (run row27758Orientation.signs 32 0xa062a2818271a0618741849021608296a1656574617492538690526032506540762052636072706276945273974175413250321052a686957194609465749764))).map Grid.toRows)
private def box27758_6_gram31_run32 : Option (Grid 12) := box27758_6_gram31_run32Rows.map Grid.ofRows
private theorem box27758_6_gram31_run32_eq : (box27758_6_gram31_run0.bind (run row27758Orientation.signs 32 0xa062a2818271a0618741849021608296a1656574617492538690526032506540762052636072706276945273974175413250321052a686957194609465749764)) = box27758_6_gram31_run32 := by decide +kernel

private theorem box27758_6_gram31_run : box27758_6_gram30_left.bind (run row27758Orientation.signs 64 0xa062a2818271a0618741849021608296a1656574617492538690526032506540762052636072706276945273974175413250321052a68695719460946574976473647054859390537591809152612160954065407620709460949764705490537591978153414031762061946094705481939053759143915091978197419541) = box27758_6_gram31_run32 :=
  run_from_eq row27758Orientation.signs 32 32 0xa062a2818271a0618741849021608296a1656574617492538690526032506540762052636072706276945273974175413250321052a68695719460946574976473647054859390537591809152612160954065407620709460949764705490537591978153414031762061946094705481939053759143915091978197419541 box27758_6_gram31_run0_eq (box27758_6_gram31_run32_eq)

def box27758_6_gram31 : Tree 12 := .close 64 0xa062a2818271a0618741849021608296a1656574617492538690526032506540762052636072706276945273974175413250321052a68695719460946574976473647054859390537591809152612160954065407620709460949764705490537591978153414031762061946094705481939053759143915091978197419541
private theorem box27758_6_gram31_checked : box27758_6_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram31_run (by decide +kernel)

private def box27758_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram30_right.bind (run row27758Orientation.signs 16 0x7620705453414031709460947584859384935391439150914091974195419031))).map Grid.toRows)
private def box27758_6_gram32_run0 : Option (Grid 12) := box27758_6_gram32_run0Rows.map Grid.ofRows
private theorem box27758_6_gram32_run0_eq : (box27758_6_gram30_right.bind (run row27758Orientation.signs 16 0x7620705453414031709460947584859384935391439150914091974195419031)) = box27758_6_gram32_run0 := by decide +kernel

private theorem box27758_6_gram32_run : box27758_6_gram30_right.bind (run row27758Orientation.signs 16 0x7620705453414031709460947584859384935391439150914091974195419031) = box27758_6_gram32_run0 :=
  box27758_6_gram32_run0_eq

private def box27758_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram32_run0 0 0 4 6 (-81349923284177) false).map Grid.toRows)
private def box27758_6_gram32_left : Option (Grid 12) := box27758_6_gram32_leftRows.map Grid.ofRows
private theorem box27758_6_gram32_left_eq : splitChild? row27758Orientation.signs box27758_6_gram32_run0 0 0 4 6 (-81349923284177) false = box27758_6_gram32_left := by decide +kernel

private def box27758_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram32_run0 0 0 4 6 (-81349923284177) true).map Grid.toRows)
private def box27758_6_gram32_right : Option (Grid 12) := box27758_6_gram32_rightRows.map Grid.ofRows
private theorem box27758_6_gram32_right_eq : splitChild? row27758Orientation.signs box27758_6_gram32_run0 0 0 4 6 (-81349923284177) true = box27758_6_gram32_right := by decide +kernel

private def box27758_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram32_left.bind (run row27758Orientation.signs 22 0xa061a1656574762070547541719497647620705475417194976476207054a164a06270627591619460949764))).map Grid.toRows)
private def box27758_6_gram33_run0 : Option (Grid 12) := box27758_6_gram33_run0Rows.map Grid.ofRows
private theorem box27758_6_gram33_run0_eq : (box27758_6_gram32_left.bind (run row27758Orientation.signs 22 0xa061a1656574762070547541719497647620705475417194976476207054a164a06270627591619460949764)) = box27758_6_gram33_run0 := by decide +kernel

private theorem box27758_6_gram33_run : box27758_6_gram32_left.bind (run row27758Orientation.signs 22 0xa061a1656574762070547541719497647620705475417194976476207054a164a06270627591619460949764) = box27758_6_gram33_run0 :=
  box27758_6_gram33_run0_eq

private def box27758_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram33_run0 0 0 1 9 (118309234978946) false).map Grid.toRows)
private def box27758_6_gram33_left : Option (Grid 12) := box27758_6_gram33_leftRows.map Grid.ofRows
private theorem box27758_6_gram33_left_eq : splitChild? row27758Orientation.signs box27758_6_gram33_run0 0 0 1 9 (118309234978946) false = box27758_6_gram33_left := by decide +kernel

private def box27758_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram33_run0 0 0 1 9 (118309234978946) true).map Grid.toRows)
private def box27758_6_gram33_right : Option (Grid 12) := box27758_6_gram33_rightRows.map Grid.ofRows
private theorem box27758_6_gram33_right_eq : splitChild? row27758Orientation.signs box27758_6_gram33_run0 0 0 1 9 (118309234978946) true = box27758_6_gram33_right := by decide +kernel

private def box27758_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram33_left.bind (run row27758Orientation.signs 10 0x6094905360727641534140316194705443915091))).map Grid.toRows)
private def box27758_6_gram34_run0 : Option (Grid 12) := box27758_6_gram34_run0Rows.map Grid.ofRows
private theorem box27758_6_gram34_run0_eq : (box27758_6_gram33_left.bind (run row27758Orientation.signs 10 0x6094905360727641534140316194705443915091)) = box27758_6_gram34_run0 := by decide +kernel

private theorem box27758_6_gram34_run : box27758_6_gram33_left.bind (run row27758Orientation.signs 10 0x6094905360727641534140316194705443915091) = box27758_6_gram34_run0 :=
  box27758_6_gram34_run0_eq

def box27758_6_gram34 : Tree 12 := .close 10 0x6094905360727641534140316194705443915091
private theorem box27758_6_gram34_checked : box27758_6_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram34_run (by decide +kernel)

private def box27758_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram33_right.bind (run row27758Orientation.signs 14 0x85bab5848593a8415341a450a495a165659461944391509195419031))).map Grid.toRows)
private def box27758_6_gram35_run0 : Option (Grid 12) := box27758_6_gram35_run0Rows.map Grid.ofRows
private theorem box27758_6_gram35_run0_eq : (box27758_6_gram33_right.bind (run row27758Orientation.signs 14 0x85bab5848593a8415341a450a495a165659461944391509195419031)) = box27758_6_gram35_run0 := by decide +kernel

private theorem box27758_6_gram35_run : box27758_6_gram33_right.bind (run row27758Orientation.signs 14 0x85bab5848593a8415341a450a495a165659461944391509195419031) = box27758_6_gram35_run0 :=
  box27758_6_gram35_run0_eq

def box27758_6_gram35 : Tree 12 := .close 14 0x85bab5848593a8415341a450a495a165659461944391509195419031
private theorem box27758_6_gram35_checked : box27758_6_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram35_run (by decide +kernel)

def box27758_6_gram33 : Tree 12 := .split 22 0xa061a1656574762070547541719497647620705475417194976476207054a164a06270627591619460949764 1 9 (118309234978946) box27758_6_gram34 box27758_6_gram35
private theorem box27758_6_gram33_checked : box27758_6_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram33_run box27758_6_gram33_left_eq box27758_6_gram33_right_eq box27758_6_gram34_checked box27758_6_gram35_checked

private def box27758_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram32_right.bind (run row27758Orientation.signs 6 0x976476207054759160949764))).map Grid.toRows)
private def box27758_6_gram36_run0 : Option (Grid 12) := box27758_6_gram36_run0Rows.map Grid.ofRows
private theorem box27758_6_gram36_run0_eq : (box27758_6_gram32_right.bind (run row27758Orientation.signs 6 0x976476207054759160949764)) = box27758_6_gram36_run0 := by decide +kernel

private theorem box27758_6_gram36_run : box27758_6_gram32_right.bind (run row27758Orientation.signs 6 0x976476207054759160949764) = box27758_6_gram36_run0 :=
  box27758_6_gram36_run0_eq

private def box27758_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram36_run0 0 0 1 9 (118309234978946) false).map Grid.toRows)
private def box27758_6_gram36_left : Option (Grid 12) := box27758_6_gram36_leftRows.map Grid.ofRows
private theorem box27758_6_gram36_left_eq : splitChild? row27758Orientation.signs box27758_6_gram36_run0 0 0 1 9 (118309234978946) false = box27758_6_gram36_left := by decide +kernel

private def box27758_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram36_run0 0 0 1 9 (118309234978946) true).map Grid.toRows)
private def box27758_6_gram36_right : Option (Grid 12) := box27758_6_gram36_rightRows.map Grid.ofRows
private theorem box27758_6_gram36_right_eq : splitChild? row27758Orientation.signs box27758_6_gram36_run0 0 0 1 9 (118309234978946) true = box27758_6_gram36_right := by decide +kernel

private def box27758_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram36_left.bind (run row27758Orientation.signs 32 0x60a5a085a06565748593a06280915091a871a761a06165407620a895a1657194709460946574976470549053534140317620659461946094705485938193759143915091874195419031))).map Grid.toRows)
private def box27758_6_gram37_run0 : Option (Grid 12) := box27758_6_gram37_run0Rows.map Grid.ofRows
private theorem box27758_6_gram37_run0_eq : (box27758_6_gram36_left.bind (run row27758Orientation.signs 32 0x60a5a085a06565748593a06280915091a871a761a06165407620a895a1657194709460946574976470549053534140317620659461946094705485938193759143915091874195419031)) = box27758_6_gram37_run0 := by decide +kernel

private def box27758_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram37_run0.bind (run row27758Orientation.signs 5 0x60a5a085a06565748593))).map Grid.toRows)
private def box27758_6_gram37_run32 : Option (Grid 12) := box27758_6_gram37_run32Rows.map Grid.ofRows
private theorem box27758_6_gram37_run32_eq : (box27758_6_gram37_run0.bind (run row27758Orientation.signs 5 0x60a5a085a06565748593)) = box27758_6_gram37_run32 := by decide +kernel

private theorem box27758_6_gram37_run : box27758_6_gram36_left.bind (run row27758Orientation.signs 37 0x60a5a085a06565748593a06280915091a871a761a06165407620a895a1657194709460946574976470549053534140317620659461946094705485938193759143915091874195419031) = box27758_6_gram37_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0x60a5a085a06565748593a06280915091a871a761a06165407620a895a1657194709460946574976470549053534140317620659461946094705485938193759143915091874195419031 box27758_6_gram37_run0_eq (box27758_6_gram37_run32_eq)

def box27758_6_gram37 : Tree 12 := .close 37 0x60a5a085a06565748593a06280915091a871a761a06165407620a895a1657194709460946574976470549053534140317620659461946094705485938193759143915091874195419031
private theorem box27758_6_gram37_checked : box27758_6_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram37_run (by decide +kernel)

private def box27758_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram36_right.bind (run row27758Orientation.signs 29 0x50a660a5a085a084a064a061a4506540a16560946543a0628091a06185414031a495a16565946394619460948193654384914391509195419031))).map Grid.toRows)
private def box27758_6_gram38_run0 : Option (Grid 12) := box27758_6_gram38_run0Rows.map Grid.ofRows
private theorem box27758_6_gram38_run0_eq : (box27758_6_gram36_right.bind (run row27758Orientation.signs 29 0x50a660a5a085a084a064a061a4506540a16560946543a0628091a06185414031a495a16565946394619460948193654384914391509195419031)) = box27758_6_gram38_run0 := by decide +kernel

private theorem box27758_6_gram38_run : box27758_6_gram36_right.bind (run row27758Orientation.signs 29 0x50a660a5a085a084a064a061a4506540a16560946543a0628091a06185414031a495a16565946394619460948193654384914391509195419031) = box27758_6_gram38_run0 :=
  box27758_6_gram38_run0_eq

def box27758_6_gram38 : Tree 12 := .close 29 0x50a660a5a085a084a064a061a4506540a16560946543a0628091a06185414031a495a16565946394619460948193654384914391509195419031
private theorem box27758_6_gram38_checked : box27758_6_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram38_run (by decide +kernel)

def box27758_6_gram36 : Tree 12 := .split 6 0x976476207054759160949764 1 9 (118309234978946) box27758_6_gram37 box27758_6_gram38
private theorem box27758_6_gram36_checked : box27758_6_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram36_run box27758_6_gram36_left_eq box27758_6_gram36_right_eq box27758_6_gram37_checked box27758_6_gram38_checked

def box27758_6_gram32 : Tree 12 := .split 16 0x7620705453414031709460947584859384935391439150914091974195419031 4 6 (-81349923284177) box27758_6_gram33 box27758_6_gram36
private theorem box27758_6_gram32_checked : box27758_6_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram32_run box27758_6_gram32_left_eq box27758_6_gram32_right_eq box27758_6_gram33_checked box27758_6_gram36_checked

def box27758_6_gram30 : Tree 12 := .split 0 0x0 1 9 (108524268366935) box27758_6_gram31 box27758_6_gram32
private theorem box27758_6_gram30_checked : box27758_6_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram30_run box27758_6_gram30_left_eq box27758_6_gram30_right_eq box27758_6_gram31_checked box27758_6_gram32_checked

def box27758_6_gram26 : Tree 12 := .split 3 0x403181934391 4 6 (-92715742484437) box27758_6_gram27 box27758_6_gram30
private theorem box27758_6_gram26_checked : box27758_6_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram26_run box27758_6_gram26_left_eq box27758_6_gram26_right_eq box27758_6_gram27_checked box27758_6_gram30_checked

def box27758_6_gram24 : Tree 12 := .split 0 0x0 1 9 (88954335142914) box27758_6_gram25 box27758_6_gram26
private theorem box27758_6_gram24_checked : box27758_6_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram24_run box27758_6_gram24_left_eq box27758_6_gram24_right_eq box27758_6_gram25_checked box27758_6_gram26_checked

private theorem box27758_6_gram39_run : box27758_6_gram23_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram23_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram23_right

private def box27758_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram23_right 0 0 1 9 (88954335142914) false).map Grid.toRows)
private def box27758_6_gram39_left : Option (Grid 12) := box27758_6_gram39_leftRows.map Grid.ofRows
private theorem box27758_6_gram39_left_eq : splitChild? row27758Orientation.signs box27758_6_gram23_right 0 0 1 9 (88954335142914) false = box27758_6_gram39_left := by decide +kernel

private def box27758_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram23_right 0 0 1 9 (88954335142914) true).map Grid.toRows)
private def box27758_6_gram39_right : Option (Grid 12) := box27758_6_gram39_rightRows.map Grid.ofRows
private theorem box27758_6_gram39_right_eq : splitChild? row27758Orientation.signs box27758_6_gram23_right 0 0 1 9 (88954335142914) true = box27758_6_gram39_right := by decide +kernel

private def box27758_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram39_left.bind (run row27758Orientation.signs 32 0xa495a95032505210a0512130a1548593732052a6a4956594a0628491a9509540823070546593809360939053a062759150919781a051534140318193609343918091915390535341327095407354705475914391509140919741))).map Grid.toRows)
private def box27758_6_gram40_run0 : Option (Grid 12) := box27758_6_gram40_run0Rows.map Grid.ofRows
private theorem box27758_6_gram40_run0_eq : (box27758_6_gram39_left.bind (run row27758Orientation.signs 32 0xa495a95032505210a0512130a1548593732052a6a4956594a0628491a9509540823070546593809360939053a062759150919781a051534140318193609343918091915390535341327095407354705475914391509140919741)) = box27758_6_gram40_run0 := by decide +kernel

private def box27758_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram40_run0.bind (run row27758Orientation.signs 13 0xa495a95032505210a0512130a1548593732052a6a4956594a062))).map Grid.toRows)
private def box27758_6_gram40_run32 : Option (Grid 12) := box27758_6_gram40_run32Rows.map Grid.ofRows
private theorem box27758_6_gram40_run32_eq : (box27758_6_gram40_run0.bind (run row27758Orientation.signs 13 0xa495a95032505210a0512130a1548593732052a6a4956594a062)) = box27758_6_gram40_run32 := by decide +kernel

private theorem box27758_6_gram40_run : box27758_6_gram39_left.bind (run row27758Orientation.signs 45 0xa495a95032505210a0512130a1548593732052a6a4956594a0628491a9509540823070546593809360939053a062759150919781a051534140318193609343918091915390535341327095407354705475914391509140919741) = box27758_6_gram40_run32 :=
  run_from_eq row27758Orientation.signs 32 13 0xa495a95032505210a0512130a1548593732052a6a4956594a0628491a9509540823070546593809360939053a062759150919781a051534140318193609343918091915390535341327095407354705475914391509140919741 box27758_6_gram40_run0_eq (box27758_6_gram40_run32_eq)

private def box27758_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram40_run32 0 0 4 6 (-47252465683395) false).map Grid.toRows)
private def box27758_6_gram40_left : Option (Grid 12) := box27758_6_gram40_leftRows.map Grid.ofRows
private theorem box27758_6_gram40_left_eq : splitChild? row27758Orientation.signs box27758_6_gram40_run32 0 0 4 6 (-47252465683395) false = box27758_6_gram40_left := by decide +kernel

private def box27758_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram40_run32 0 0 4 6 (-47252465683395) true).map Grid.toRows)
private def box27758_6_gram40_right : Option (Grid 12) := box27758_6_gram40_rightRows.map Grid.ofRows
private theorem box27758_6_gram40_right_eq : splitChild? row27758Orientation.signs box27758_6_gram40_run32 0 0 4 6 (-47252465683395) true = box27758_6_gram40_right := by decide +kernel

private def box27758_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram40_left.bind (run row27758Orientation.signs 31 0x41a5a185a184a841a45085baa896a184a084a064a154b590a950a450b9a8a896a084a064b072a950a450a051a896a154a950a450a062a05186946094a154))).map Grid.toRows)
private def box27758_6_gram41_run0 : Option (Grid 12) := box27758_6_gram41_run0Rows.map Grid.ofRows
private theorem box27758_6_gram41_run0_eq : (box27758_6_gram40_left.bind (run row27758Orientation.signs 31 0x41a5a185a184a841a45085baa896a184a084a064a154b590a950a450b9a8a896a084a064b072a950a450a051a896a154a950a450a062a05186946094a154)) = box27758_6_gram41_run0 := by decide +kernel

private theorem box27758_6_gram41_run : box27758_6_gram40_left.bind (run row27758Orientation.signs 31 0x41a5a185a184a841a45085baa896a184a084a064a154b590a950a450b9a8a896a084a064b072a950a450a051a896a154a950a450a062a05186946094a154) = box27758_6_gram41_run0 :=
  box27758_6_gram41_run0_eq

def box27758_6_gram41 : Tree 12 := .close 31 0x41a5a185a184a841a45085baa896a184a084a064a154b590a950a450b9a8a896a084a064b072a950a450a051a896a154a950a450a062a05186946094a154
private theorem box27758_6_gram41_checked : box27758_6_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram41_run (by decide +kernel)

private def box27758_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram40_right.bind (run row27758Orientation.signs 32 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398a896a2968296736452739253a0527632a0515231a950925032502130a29673645273a182a05276325231a950925032502130a29682967364527321739253a05276325231a9509250325021305210a296736452732173a0527632925032502130a296a98673645273763292503250521052a6a896869465947364764242812130))).map Grid.toRows)
private def box27758_6_gram42_run0 : Option (Grid 12) := box27758_6_gram42_run0Rows.map Grid.ofRows
private theorem box27758_6_gram42_run0_eq : (box27758_6_gram40_right.bind (run row27758Orientation.signs 32 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398a896a2968296736452739253a0527632a0515231a950925032502130a29673645273a182a05276325231a950925032502130a29682967364527321739253a05276325231a9509250325021305210a296736452732173a0527632925032502130a296a98673645273763292503250521052a6a896869465947364764242812130)) = box27758_6_gram42_run0 := by decide +kernel

private def box27758_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram42_run0.bind (run row27758Orientation.signs 32 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398a896a2968296736452739253a0527632a0515231a950925032502130a29673645273a182a05276325231a950925032502130a29682967364527321739253a052))).map Grid.toRows)
private def box27758_6_gram42_run32 : Option (Grid 12) := box27758_6_gram42_run32Rows.map Grid.ofRows
private theorem box27758_6_gram42_run32_eq : (box27758_6_gram42_run0.bind (run row27758Orientation.signs 32 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398a896a2968296736452739253a0527632a0515231a950925032502130a29673645273a182a05276325231a950925032502130a29682967364527321739253a052)) = box27758_6_gram42_run32 := by decide +kernel

private def box27758_6_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram42_run32.bind (run row27758Orientation.signs 22 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398))).map Grid.toRows)
private def box27758_6_gram42_run64 : Option (Grid 12) := box27758_6_gram42_run64Rows.map Grid.ofRows
private theorem box27758_6_gram42_run64_eq : (box27758_6_gram42_run32.bind (run row27758Orientation.signs 22 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398)) = box27758_6_gram42_run64 := by decide +kernel

private theorem box27758_6_gram42_run : box27758_6_gram40_right.bind (run row27758Orientation.signs 86 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398a896a2968296736452739253a0527632a0515231a950925032502130a29673645273a182a05276325231a950925032502130a29682967364527321739253a05276325231a9509250325021305210a296736452732173a0527632925032502130a296a98673645273763292503250521052a6a896869465947364764242812130) = box27758_6_gram42_run64 :=
  run_from_eq row27758Orientation.signs 32 54 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398a896a2968296736452739253a0527632a0515231a950925032502130a29673645273a182a05276325231a950925032502130a29682967364527321739253a05276325231a9509250325021305210a296736452732173a0527632925032502130a296a98673645273763292503250521052a6a896869465947364764242812130 box27758_6_gram42_run0_eq (run_from_eq row27758Orientation.signs 32 22 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398a896a2968296736452739253a0527632a0515231a950925032502130a29673645273a182a05276325231a950925032502130a29682967364527321739253a052 box27758_6_gram42_run32_eq (box27758_6_gram42_run64_eq))

def box27758_6_gram42 : Tree 12 := .close 86 0x85a2a852a296829686a56574a86452a35273a9539253a382a852a35276325231a390a450925032502130a398a896a2968296736452739253a0527632a0515231a950925032502130a29673645273a182a05276325231a950925032502130a29682967364527321739253a05276325231a9509250325021305210a296736452732173a0527632925032502130a296a98673645273763292503250521052a6a896869465947364764242812130
private theorem box27758_6_gram42_checked : box27758_6_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram42_run (by decide +kernel)

def box27758_6_gram40 : Tree 12 := .split 45 0xa495a95032505210a0512130a1548593732052a6a4956594a0628491a9509540823070546593809360939053a062759150919781a051534140318193609343918091915390535341327095407354705475914391509140919741 4 6 (-47252465683395) box27758_6_gram41 box27758_6_gram42
private theorem box27758_6_gram40_checked : box27758_6_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram40_run box27758_6_gram40_left_eq box27758_6_gram40_right_eq box27758_6_gram41_checked box27758_6_gram42_checked

private def box27758_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram39_right.bind (run row27758Orientation.signs 4 0x5240619343915091))).map Grid.toRows)
private def box27758_6_gram43_run0 : Option (Grid 12) := box27758_6_gram43_run0Rows.map Grid.ofRows
private theorem box27758_6_gram43_run0_eq : (box27758_6_gram39_right.bind (run row27758Orientation.signs 4 0x5240619343915091)) = box27758_6_gram43_run0 := by decide +kernel

private theorem box27758_6_gram43_run : box27758_6_gram39_right.bind (run row27758Orientation.signs 4 0x5240619343915091) = box27758_6_gram43_run0 :=
  box27758_6_gram43_run0_eq

private def box27758_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram43_run0 0 0 4 6 (-47252465683395) false).map Grid.toRows)
private def box27758_6_gram43_left : Option (Grid 12) := box27758_6_gram43_leftRows.map Grid.ofRows
private theorem box27758_6_gram43_left_eq : splitChild? row27758Orientation.signs box27758_6_gram43_run0 0 0 4 6 (-47252465683395) false = box27758_6_gram43_left := by decide +kernel

private def box27758_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram43_run0 0 0 4 6 (-47252465683395) true).map Grid.toRows)
private def box27758_6_gram43_right : Option (Grid 12) := box27758_6_gram43_rightRows.map Grid.ofRows
private theorem box27758_6_gram43_right_eq : splitChild? row27758Orientation.signs box27758_6_gram43_run0 0 0 4 6 (-47252465683395) true = box27758_6_gram43_right := by decide +kernel

private theorem box27758_6_gram44_run : box27758_6_gram43_left.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram43_left :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram43_left

private def box27758_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram43_left 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27758_6_gram44_left : Option (Grid 12) := box27758_6_gram44_leftRows.map Grid.ofRows
private theorem box27758_6_gram44_left_eq : splitChild? row27758Orientation.signs box27758_6_gram43_left 0 0 1 9 (108524268366935) false = box27758_6_gram44_left := by decide +kernel

private def box27758_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram43_left 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27758_6_gram44_right : Option (Grid 12) := box27758_6_gram44_rightRows.map Grid.ofRows
private theorem box27758_6_gram44_right_eq : splitChild? row27758Orientation.signs box27758_6_gram43_left 0 0 1 9 (108524268366935) true = box27758_6_gram44_right := by decide +kernel

private def box27758_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram44_left.bind (run row27758Orientation.signs 31 0x7620521021307054859375918091325052a6a495709460949764905332709540654076206094736470549053759197815341403181934391509197419541))).map Grid.toRows)
private def box27758_6_gram45_run0 : Option (Grid 12) := box27758_6_gram45_run0Rows.map Grid.ofRows
private theorem box27758_6_gram45_run0_eq : (box27758_6_gram44_left.bind (run row27758Orientation.signs 31 0x7620521021307054859375918091325052a6a495709460949764905332709540654076206094736470549053759197815341403181934391509197419541)) = box27758_6_gram45_run0 := by decide +kernel

private theorem box27758_6_gram45_run : box27758_6_gram44_left.bind (run row27758Orientation.signs 31 0x7620521021307054859375918091325052a6a495709460949764905332709540654076206094736470549053759197815341403181934391509197419541) = box27758_6_gram45_run0 :=
  box27758_6_gram45_run0_eq

private def box27758_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram45_run0 0 0 4 6 (-58618284883656) false).map Grid.toRows)
private def box27758_6_gram45_left : Option (Grid 12) := box27758_6_gram45_leftRows.map Grid.ofRows
private theorem box27758_6_gram45_left_eq : splitChild? row27758Orientation.signs box27758_6_gram45_run0 0 0 4 6 (-58618284883656) false = box27758_6_gram45_left := by decide +kernel

private def box27758_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram45_run0 0 0 4 6 (-58618284883656) true).map Grid.toRows)
private def box27758_6_gram45_right : Option (Grid 12) := box27758_6_gram45_rightRows.map Grid.ofRows
private theorem box27758_6_gram45_right_eq : splitChild? row27758Orientation.signs box27758_6_gram45_run0 0 0 4 6 (-58618284883656) true = box27758_6_gram45_right := by decide +kernel

private def box27758_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram45_left.bind (run row27758Orientation.signs 32 0x7465756465a3a382a852a35276323250a39852a6a896a2968296869565747364526392537632a95032507364527352637632a0613250a1656574736452735263a06275913250654076206194609497647364526332506540))).map Grid.toRows)
private def box27758_6_gram46_run0 : Option (Grid 12) := box27758_6_gram46_run0Rows.map Grid.ofRows
private theorem box27758_6_gram46_run0_eq : (box27758_6_gram45_left.bind (run row27758Orientation.signs 32 0x7465756465a3a382a852a35276323250a39852a6a896a2968296869565747364526392537632a95032507364527352637632a0613250a1656574736452735263a06275913250654076206194609497647364526332506540)) = box27758_6_gram46_run0 := by decide +kernel

private def box27758_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram46_run0.bind (run row27758Orientation.signs 12 0x7465756465a3a382a852a35276323250a39852a6a896a296))).map Grid.toRows)
private def box27758_6_gram46_run32 : Option (Grid 12) := box27758_6_gram46_run32Rows.map Grid.ofRows
private theorem box27758_6_gram46_run32_eq : (box27758_6_gram46_run0.bind (run row27758Orientation.signs 12 0x7465756465a3a382a852a35276323250a39852a6a896a296)) = box27758_6_gram46_run32 := by decide +kernel

private theorem box27758_6_gram46_run : box27758_6_gram45_left.bind (run row27758Orientation.signs 44 0x7465756465a3a382a852a35276323250a39852a6a896a2968296869565747364526392537632a95032507364527352637632a0613250a1656574736452735263a06275913250654076206194609497647364526332506540) = box27758_6_gram46_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x7465756465a3a382a852a35276323250a39852a6a896a2968296869565747364526392537632a95032507364527352637632a0613250a1656574736452735263a06275913250654076206194609497647364526332506540 box27758_6_gram46_run0_eq (box27758_6_gram46_run32_eq)

def box27758_6_gram46 : Tree 12 := .close 44 0x7465756465a3a382a852a35276323250a39852a6a896a2968296869565747364526392537632a95032507364527352637632a0613250a1656574736452735263a06275913250654076206194609497647364526332506540
private theorem box27758_6_gram46_checked : box27758_6_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram46_run (by decide +kernel)

private def box27758_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram45_right.bind (run row27758Orientation.signs 32 0x85a2a85252a0a09852a6a896a296829686956574a06492537632a061a950a4503250a16565747364527352637632a061325052a6a16573645263a06232506540762052a6619460946540))).map Grid.toRows)
private def box27758_6_gram47_run0 : Option (Grid 12) := box27758_6_gram47_run0Rows.map Grid.ofRows
private theorem box27758_6_gram47_run0_eq : (box27758_6_gram45_right.bind (run row27758Orientation.signs 32 0x85a2a85252a0a09852a6a896a296829686956574a06492537632a061a950a4503250a16565747364527352637632a061325052a6a16573645263a06232506540762052a6619460946540)) = box27758_6_gram47_run0 := by decide +kernel

private def box27758_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram47_run0.bind (run row27758Orientation.signs 5 0x85a2a85252a0a09852a6))).map Grid.toRows)
private def box27758_6_gram47_run32 : Option (Grid 12) := box27758_6_gram47_run32Rows.map Grid.ofRows
private theorem box27758_6_gram47_run32_eq : (box27758_6_gram47_run0.bind (run row27758Orientation.signs 5 0x85a2a85252a0a09852a6)) = box27758_6_gram47_run32 := by decide +kernel

private theorem box27758_6_gram47_run : box27758_6_gram45_right.bind (run row27758Orientation.signs 37 0x85a2a85252a0a09852a6a896a296829686956574a06492537632a061a950a4503250a16565747364527352637632a061325052a6a16573645263a06232506540762052a6619460946540) = box27758_6_gram47_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0x85a2a85252a0a09852a6a896a296829686956574a06492537632a061a950a4503250a16565747364527352637632a061325052a6a16573645263a06232506540762052a6619460946540 box27758_6_gram47_run0_eq (box27758_6_gram47_run32_eq)

def box27758_6_gram47 : Tree 12 := .close 37 0x85a2a85252a0a09852a6a896a296829686956574a06492537632a061a950a4503250a16565747364527352637632a061325052a6a16573645263a06232506540762052a6619460946540
private theorem box27758_6_gram47_checked : box27758_6_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram47_run (by decide +kernel)

def box27758_6_gram45 : Tree 12 := .split 31 0x7620521021307054859375918091325052a6a495709460949764905332709540654076206094736470549053759197815341403181934391509197419541 4 6 (-58618284883656) box27758_6_gram46 box27758_6_gram47
private theorem box27758_6_gram45_checked : box27758_6_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram45_run box27758_6_gram45_left_eq box27758_6_gram45_right_eq box27758_6_gram46_checked box27758_6_gram47_checked

private def box27758_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram44_right.bind (run row27758Orientation.signs 19 0xa06260538091a8956094b5848593659390538741534150414031a49584938193439150919541))).map Grid.toRows)
private def box27758_6_gram48_run0 : Option (Grid 12) := box27758_6_gram48_run0Rows.map Grid.ofRows
private theorem box27758_6_gram48_run0_eq : (box27758_6_gram44_right.bind (run row27758Orientation.signs 19 0xa06260538091a8956094b5848593659390538741534150414031a49584938193439150919541)) = box27758_6_gram48_run0 := by decide +kernel

private theorem box27758_6_gram48_run : box27758_6_gram44_right.bind (run row27758Orientation.signs 19 0xa06260538091a8956094b5848593659390538741534150414031a49584938193439150919541) = box27758_6_gram48_run0 :=
  box27758_6_gram48_run0_eq

private def box27758_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram48_run0 0 0 4 6 (-58618284883656) false).map Grid.toRows)
private def box27758_6_gram48_left : Option (Grid 12) := box27758_6_gram48_leftRows.map Grid.ofRows
private theorem box27758_6_gram48_left_eq : splitChild? row27758Orientation.signs box27758_6_gram48_run0 0 0 4 6 (-58618284883656) false = box27758_6_gram48_left := by decide +kernel

private def box27758_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram48_run0 0 0 4 6 (-58618284883656) true).map Grid.toRows)
private def box27758_6_gram48_right : Option (Grid 12) := box27758_6_gram48_rightRows.map Grid.ofRows
private theorem box27758_6_gram48_right_eq : splitChild? row27758Orientation.signs box27758_6_gram48_run0 0 0 4 6 (-58618284883656) true = box27758_6_gram48_right := by decide +kernel

private def box27758_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram48_left.bind (run row27758Orientation.signs 24 0x41a5a184a460a450a08585baa896a084a950a450a061a154a450a495a950a061a1656593a06265408694639461946094))).map Grid.toRows)
private def box27758_6_gram49_run0 : Option (Grid 12) := box27758_6_gram49_run0Rows.map Grid.ofRows
private theorem box27758_6_gram49_run0_eq : (box27758_6_gram48_left.bind (run row27758Orientation.signs 24 0x41a5a184a460a450a08585baa896a084a950a450a061a154a450a495a950a061a1656593a06265408694639461946094)) = box27758_6_gram49_run0 := by decide +kernel

private theorem box27758_6_gram49_run : box27758_6_gram48_left.bind (run row27758Orientation.signs 24 0x41a5a184a460a450a08585baa896a084a950a450a061a154a450a495a950a061a1656593a06265408694639461946094) = box27758_6_gram49_run0 :=
  box27758_6_gram49_run0_eq

def box27758_6_gram49 : Tree 12 := .close 24 0x41a5a184a460a450a08585baa896a084a950a450a061a154a450a495a950a061a1656593a06265408694639461946094
private theorem box27758_6_gram49_checked : box27758_6_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram49_run (by decide +kernel)

private def box27758_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram48_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a064a841a450654085a6a16586946094859365938493a871a06153415041403165404396a16563946194609461846540))).map Grid.toRows)
private def box27758_6_gram50_run0 : Option (Grid 12) := box27758_6_gram50_run0Rows.map Grid.ofRows
private theorem box27758_6_gram50_run0_eq : (box27758_6_gram48_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a064a841a450654085a6a16586946094859365938493a871a06153415041403165404396a16563946194609461846540)) = box27758_6_gram50_run0 := by decide +kernel

private theorem box27758_6_gram50_run : box27758_6_gram48_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a064a841a450654085a6a16586946094859365938493a871a06153415041403165404396a16563946194609461846540) = box27758_6_gram50_run0 :=
  box27758_6_gram50_run0_eq

def box27758_6_gram50 : Tree 12 := .close 27 0x60a5a085a084a064a841a450654085a6a16586946094859365938493a871a06153415041403165404396a16563946194609461846540
private theorem box27758_6_gram50_checked : box27758_6_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram50_run (by decide +kernel)

def box27758_6_gram48 : Tree 12 := .split 19 0xa06260538091a8956094b5848593659390538741534150414031a49584938193439150919541 4 6 (-58618284883656) box27758_6_gram49 box27758_6_gram50
private theorem box27758_6_gram48_checked : box27758_6_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram48_run box27758_6_gram48_left_eq box27758_6_gram48_right_eq box27758_6_gram49_checked box27758_6_gram50_checked

def box27758_6_gram44 : Tree 12 := .split 0 0x0 1 9 (108524268366935) box27758_6_gram45 box27758_6_gram48
private theorem box27758_6_gram44_checked : box27758_6_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram44_run box27758_6_gram44_left_eq box27758_6_gram44_right_eq box27758_6_gram45_checked box27758_6_gram48_checked

private def box27758_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram43_right.bind (run row27758Orientation.signs 8 0x52406094659353415041403143969764))).map Grid.toRows)
private def box27758_6_gram51_run0 : Option (Grid 12) := box27758_6_gram51_run0Rows.map Grid.ofRows
private theorem box27758_6_gram51_run0_eq : (box27758_6_gram43_right.bind (run row27758Orientation.signs 8 0x52406094659353415041403143969764)) = box27758_6_gram51_run0 := by decide +kernel

private theorem box27758_6_gram51_run : box27758_6_gram43_right.bind (run row27758Orientation.signs 8 0x52406094659353415041403143969764) = box27758_6_gram51_run0 :=
  box27758_6_gram51_run0_eq

private def box27758_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram51_run0 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27758_6_gram51_left : Option (Grid 12) := box27758_6_gram51_leftRows.map Grid.ofRows
private theorem box27758_6_gram51_left_eq : splitChild? row27758Orientation.signs box27758_6_gram51_run0 0 0 1 9 (108524268366935) false = box27758_6_gram51_left := by decide +kernel

private def box27758_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram51_run0 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27758_6_gram51_right : Option (Grid 12) := box27758_6_gram51_rightRows.map Grid.ofRows
private theorem box27758_6_gram51_right_eq : splitChild? row27758Orientation.signs box27758_6_gram51_run0 0 0 1 9 (108524268366935) true = box27758_6_gram51_right := by decide +kernel

private def box27758_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram51_left.bind (run row27758Orientation.signs 32 0x65a3a382a852a3523250a39852a6a896a2968296a98652639253a381a871a95032509540654052a6a895a1658694526390536053a062a06132509540654052a6a1656094618465939053605387918491854153414031954065406198869463948193605343915091))).map Grid.toRows)
private def box27758_6_gram52_run0 : Option (Grid 12) := box27758_6_gram52_run0Rows.map Grid.ofRows
private theorem box27758_6_gram52_run0_eq : (box27758_6_gram51_left.bind (run row27758Orientation.signs 32 0x65a3a382a852a3523250a39852a6a896a2968296a98652639253a381a871a95032509540654052a6a895a1658694526390536053a062a06132509540654052a6a1656094618465939053605387918491854153414031954065406198869463948193605343915091)) = box27758_6_gram52_run0 := by decide +kernel

private def box27758_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram52_run0.bind (run row27758Orientation.signs 20 0x65a3a382a852a3523250a39852a6a896a2968296a98652639253a381a871a95032509540654052a6))).map Grid.toRows)
private def box27758_6_gram52_run32 : Option (Grid 12) := box27758_6_gram52_run32Rows.map Grid.ofRows
private theorem box27758_6_gram52_run32_eq : (box27758_6_gram52_run0.bind (run row27758Orientation.signs 20 0x65a3a382a852a3523250a39852a6a896a2968296a98652639253a381a871a95032509540654052a6)) = box27758_6_gram52_run32 := by decide +kernel

private theorem box27758_6_gram52_run : box27758_6_gram51_left.bind (run row27758Orientation.signs 52 0x65a3a382a852a3523250a39852a6a896a2968296a98652639253a381a871a95032509540654052a6a895a1658694526390536053a062a06132509540654052a6a1656094618465939053605387918491854153414031954065406198869463948193605343915091) = box27758_6_gram52_run32 :=
  run_from_eq row27758Orientation.signs 32 20 0x65a3a382a852a3523250a39852a6a896a2968296a98652639253a381a871a95032509540654052a6a895a1658694526390536053a062a06132509540654052a6a1656094618465939053605387918491854153414031954065406198869463948193605343915091 box27758_6_gram52_run0_eq (box27758_6_gram52_run32_eq)

def box27758_6_gram52 : Tree 12 := .close 52 0x65a3a382a852a3523250a39852a6a896a2968296a98652639253a381a871a95032509540654052a6a895a1658694526390536053a062a06132509540654052a6a1656094618465939053605387918491854153414031954065406198869463948193605343915091
private theorem box27758_6_gram52_checked : box27758_6_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram52_run (by decide +kernel)

private def box27758_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram51_right.bind (run row27758Orientation.signs 10 0x85a6a89686948593659384936543534143919541))).map Grid.toRows)
private def box27758_6_gram53_run0 : Option (Grid 12) := box27758_6_gram53_run0Rows.map Grid.ofRows
private theorem box27758_6_gram53_run0_eq : (box27758_6_gram51_right.bind (run row27758Orientation.signs 10 0x85a6a89686948593659384936543534143919541)) = box27758_6_gram53_run0 := by decide +kernel

private theorem box27758_6_gram53_run : box27758_6_gram51_right.bind (run row27758Orientation.signs 10 0x85a6a89686948593659384936543534143919541) = box27758_6_gram53_run0 :=
  box27758_6_gram53_run0_eq

def box27758_6_gram53 : Tree 12 := .close 10 0x85a6a89686948593659384936543534143919541
private theorem box27758_6_gram53_checked : box27758_6_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram53_run (by decide +kernel)

def box27758_6_gram51 : Tree 12 := .split 8 0x52406094659353415041403143969764 1 9 (108524268366935) box27758_6_gram52 box27758_6_gram53
private theorem box27758_6_gram51_checked : box27758_6_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram51_run box27758_6_gram51_left_eq box27758_6_gram51_right_eq box27758_6_gram52_checked box27758_6_gram53_checked

def box27758_6_gram43 : Tree 12 := .split 4 0x5240619343915091 4 6 (-47252465683395) box27758_6_gram44 box27758_6_gram51
private theorem box27758_6_gram43_checked : box27758_6_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram43_run box27758_6_gram43_left_eq box27758_6_gram43_right_eq box27758_6_gram44_checked box27758_6_gram51_checked

def box27758_6_gram39 : Tree 12 := .split 0 0x0 1 9 (88954335142914) box27758_6_gram40 box27758_6_gram43
private theorem box27758_6_gram39_checked : box27758_6_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram39_run box27758_6_gram39_left_eq box27758_6_gram39_right_eq box27758_6_gram40_checked box27758_6_gram43_checked

def box27758_6_gram23 : Tree 12 := .split 0 0x0 4 6 (-69984104083916) box27758_6_gram24 box27758_6_gram39
theorem box27758_6_gram23_checked : box27758_6_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram23_run box27758_6_gram23_left_eq box27758_6_gram23_right_eq box27758_6_gram24_checked box27758_6_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
