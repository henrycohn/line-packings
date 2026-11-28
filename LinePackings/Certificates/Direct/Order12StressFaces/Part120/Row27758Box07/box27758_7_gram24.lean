module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds

/-! # Gram checks for row 27758 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_7_gram24_run : box27758_7_gram23_left.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram23_left :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram23_left

private def box27758_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram23_left 0 0 1 9 (89722844770605) false).map Grid.toRows)
private def box27758_7_gram24_left : Option (Grid 12) := box27758_7_gram24_leftRows.map Grid.ofRows
private theorem box27758_7_gram24_left_eq : splitChild? row27758Orientation.signs box27758_7_gram23_left 0 0 1 9 (89722844770605) false = box27758_7_gram24_left := by decide +kernel

private def box27758_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram23_left 0 0 1 9 (89722844770605) true).map Grid.toRows)
private def box27758_7_gram24_right : Option (Grid 12) := box27758_7_gram24_rightRows.map Grid.ofRows
private theorem box27758_7_gram24_right_eq : splitChild? row27758Orientation.signs box27758_7_gram23_left 0 0 1 9 (89722844770605) true = box27758_7_gram24_right := by decide +kernel

private def box27758_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram24_left.bind (run row27758Orientation.signs 13 0x6094905360725341403195407694705475914391509140919741))).map Grid.toRows)
private def box27758_7_gram25_run0 : Option (Grid 12) := box27758_7_gram25_run0Rows.map Grid.ofRows
private theorem box27758_7_gram25_run0_eq : (box27758_7_gram24_left.bind (run row27758Orientation.signs 13 0x6094905360725341403195407694705475914391509140919741)) = box27758_7_gram25_run0 := by decide +kernel

private theorem box27758_7_gram25_run : box27758_7_gram24_left.bind (run row27758Orientation.signs 13 0x6094905360725341403195407694705475914391509140919741) = box27758_7_gram25_run0 :=
  box27758_7_gram25_run0_eq

def box27758_7_gram25 : Tree 12 := .close 13 0x6094905360725341403195407694705475914391509140919741
private theorem box27758_7_gram25_checked : box27758_7_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram25_run (by decide +kernel)

private def box27758_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram24_right.bind (run row27758Orientation.signs 3 0x403181934391))).map Grid.toRows)
private def box27758_7_gram26_run0 : Option (Grid 12) := box27758_7_gram26_run0Rows.map Grid.ofRows
private theorem box27758_7_gram26_run0_eq : (box27758_7_gram24_right.bind (run row27758Orientation.signs 3 0x403181934391)) = box27758_7_gram26_run0 := by decide +kernel

private theorem box27758_7_gram26_run : box27758_7_gram24_right.bind (run row27758Orientation.signs 3 0x403181934391) = box27758_7_gram26_run0 :=
  box27758_7_gram26_run0_eq

private def box27758_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram26_run0 0 0 4 6 (-93488898500249) false).map Grid.toRows)
private def box27758_7_gram26_left : Option (Grid 12) := box27758_7_gram26_leftRows.map Grid.ofRows
private theorem box27758_7_gram26_left_eq : splitChild? row27758Orientation.signs box27758_7_gram26_run0 0 0 4 6 (-93488898500249) false = box27758_7_gram26_left := by decide +kernel

private def box27758_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram26_run0 0 0 4 6 (-93488898500249) true).map Grid.toRows)
private def box27758_7_gram26_right : Option (Grid 12) := box27758_7_gram26_rightRows.map Grid.ofRows
private theorem box27758_7_gram26_right_eq : splitChild? row27758Orientation.signs box27758_7_gram26_run0 0 0 4 6 (-93488898500249) true = box27758_7_gram26_right := by decide +kernel

private def box27758_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram26_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_7_gram27_run0 : Option (Grid 12) := box27758_7_gram27_run0Rows.map Grid.ofRows
private theorem box27758_7_gram27_run0_eq : (box27758_7_gram26_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_7_gram27_run0 := by decide +kernel

private theorem box27758_7_gram27_run : box27758_7_gram26_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_7_gram27_run0 :=
  box27758_7_gram27_run0_eq

private def box27758_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram27_run0 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27758_7_gram27_left : Option (Grid 12) := box27758_7_gram27_leftRows.map Grid.ofRows
private theorem box27758_7_gram27_left_eq : splitChild? row27758Orientation.signs box27758_7_gram27_run0 0 0 1 9 (109226265707833) false = box27758_7_gram27_left := by decide +kernel

private def box27758_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram27_run0 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27758_7_gram27_right : Option (Grid 12) := box27758_7_gram27_rightRows.map Grid.ofRows
private theorem box27758_7_gram27_right_eq : splitChild? row27758Orientation.signs box27758_7_gram27_run0 0 0 1 9 (109226265707833) true = box27758_7_gram27_right := by decide +kernel

private def box27758_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram27_left.bind (run row27758Orientation.signs 9 0x607276946094705490537591509197419541))).map Grid.toRows)
private def box27758_7_gram28_run0 : Option (Grid 12) := box27758_7_gram28_run0Rows.map Grid.ofRows
private theorem box27758_7_gram28_run0_eq : (box27758_7_gram27_left.bind (run row27758Orientation.signs 9 0x607276946094705490537591509197419541)) = box27758_7_gram28_run0 := by decide +kernel

private theorem box27758_7_gram28_run : box27758_7_gram27_left.bind (run row27758Orientation.signs 9 0x607276946094705490537591509197419541) = box27758_7_gram28_run0 :=
  box27758_7_gram28_run0_eq

def box27758_7_gram28 : Tree 12 := .close 9 0x607276946094705490537591509197419541
private theorem box27758_7_gram28_checked : box27758_7_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram28_run (by decide +kernel)

private def box27758_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram27_right.bind (run row27758Orientation.signs 32 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274617497647364926460727062879142818671827182619741874175908290927021606540762082b786957694719497646072706287919741769471949764974176207194976470547591762097647054706275918091762060949764859390535341403176206194709460947054849381937591439150914091974195419031))).map Grid.toRows)
private def box27758_7_gram29_run0 : Option (Grid 12) := box27758_7_gram29_run0Rows.map Grid.ofRows
private theorem box27758_7_gram29_run0_eq : (box27758_7_gram27_right.bind (run row27758Orientation.signs 32 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274617497647364926460727062879142818671827182619741874175908290927021606540762082b786957694719497646072706287919741769471949764974176207194976470547591762097647054706275918091762060949764859390535341403176206194709460947054849381937591439150914091974195419031)) = box27758_7_gram29_run0 := by decide +kernel

private def box27758_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram29_run0.bind (run row27758Orientation.signs 32 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274617497647364926460727062879142818671827182619741874175908290927021606540762082b7869576947194976460727062879197417694719497649741))).map Grid.toRows)
private def box27758_7_gram29_run32 : Option (Grid 12) := box27758_7_gram29_run32Rows.map Grid.ofRows
private theorem box27758_7_gram29_run32_eq : (box27758_7_gram29_run0.bind (run row27758Orientation.signs 32 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274617497647364926460727062879142818671827182619741874175908290927021606540762082b7869576947194976460727062879197417694719497649741)) = box27758_7_gram29_run32 := by decide +kernel

private def box27758_7_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram29_run32.bind (run row27758Orientation.signs 32 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274))).map Grid.toRows)
private def box27758_7_gram29_run64 : Option (Grid 12) := box27758_7_gram29_run64Rows.map Grid.ofRows
private theorem box27758_7_gram29_run64_eq : (box27758_7_gram29_run32.bind (run row27758Orientation.signs 32 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274)) = box27758_7_gram29_run64 := by decide +kernel

private def box27758_7_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram29_run64.bind (run row27758Orientation.signs 12 0xa062a052a2818271a261875150312160539885b752976197))).map Grid.toRows)
private def box27758_7_gram29_run96 : Option (Grid 12) := box27758_7_gram29_run96Rows.map Grid.ofRows
private theorem box27758_7_gram29_run96_eq : (box27758_7_gram29_run64.bind (run row27758Orientation.signs 12 0xa062a052a2818271a261875150312160539885b752976197)) = box27758_7_gram29_run96 := by decide +kernel

private theorem box27758_7_gram29_run : box27758_7_gram27_right.bind (run row27758Orientation.signs 108 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274617497647364926460727062879142818671827182619741874175908290927021606540762082b786957694719497646072706287919741769471949764974176207194976470547591762097647054706275918091762060949764859390535341403176206194709460947054849381937591439150914091974195419031) = box27758_7_gram29_run96 :=
  run_from_eq row27758Orientation.signs 32 76 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274617497647364926460727062879142818671827182619741874175908290927021606540762082b786957694719497646072706287919741769471949764974176207194976470547591762097647054706275918091762060949764859390535341403176206194709460947054849381937591439150914091974195419031 box27758_7_gram29_run0_eq (run_from_eq row27758Orientation.signs 32 44 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274617497647364926460727062879142818671827182619741874175908290927021606540762082b7869576947194976460727062879197417694719497649741 box27758_7_gram29_run32_eq (run_from_eq row27758Orientation.signs 32 12 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274 box27758_7_gram29_run64_eq (box27758_7_gram29_run96_eq)))

def box27758_7_gram29 : Tree 12 := .close 108 0xa062a052a2818271a261875150312160539885b75297619782969276a16576947194657461749764a1826072b53287918271a26182619741874175419270327052602160654076205297b2877395a1657694719465745274617497647364926460727062879142818671827182619741874175908290927021606540762082b786957694719497646072706287919741769471949764974176207194976470547591762097647054706275918091762060949764859390535341403176206194709460947054849381937591439150914091974195419031
private theorem box27758_7_gram29_checked : box27758_7_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram29_run (by decide +kernel)

def box27758_7_gram27 : Tree 12 := .split 1 0x9764 1 9 (109226265707833) box27758_7_gram28 box27758_7_gram29
private theorem box27758_7_gram27_checked : box27758_7_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram27_run box27758_7_gram27_left_eq box27758_7_gram27_right_eq box27758_7_gram28_checked box27758_7_gram29_checked

private theorem box27758_7_gram30_run : box27758_7_gram26_right.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram26_right :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram26_right

private def box27758_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram26_right 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27758_7_gram30_left : Option (Grid 12) := box27758_7_gram30_leftRows.map Grid.ofRows
private theorem box27758_7_gram30_left_eq : splitChild? row27758Orientation.signs box27758_7_gram26_right 0 0 1 9 (109226265707833) false = box27758_7_gram30_left := by decide +kernel

private def box27758_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram26_right 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27758_7_gram30_right : Option (Grid 12) := box27758_7_gram30_rightRows.map Grid.ofRows
private theorem box27758_7_gram30_right_eq : splitChild? row27758Orientation.signs box27758_7_gram26_right 0 0 1 9 (109226265707833) true = box27758_7_gram30_right := by decide +kernel

private def box27758_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram30_left.bind (run row27758Orientation.signs 32 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a16571946094657461749764736452609250654076207694527392539053607270627591739180919741325076947194976452737591974195407620321052a67194709460946574976473647054859390537591954076207094609497647054905375918491978153414031762061946094705481937591439150919781974195419031))).map Grid.toRows)
private def box27758_7_gram31_run0 : Option (Grid 12) := box27758_7_gram31_run0Rows.map Grid.ofRows
private theorem box27758_7_gram31_run0_eq : (box27758_7_gram30_left.bind (run row27758Orientation.signs 32 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a16571946094657461749764736452609250654076207694527392539053607270627591739180919741325076947194976452737591974195407620321052a67194709460946574976473647054859390537591954076207094609497647054905375918491978153414031762061946094705481937591439150919781974195419031)) = box27758_7_gram31_run0 := by decide +kernel

private def box27758_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram31_run0.bind (run row27758Orientation.signs 32 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a16571946094657461749764736452609250654076207694527392539053607270627591739180919741325076947194976452737591974195407620321052a671947094))).map Grid.toRows)
private def box27758_7_gram31_run32 : Option (Grid 12) := box27758_7_gram31_run32Rows.map Grid.ofRows
private theorem box27758_7_gram31_run32_eq : (box27758_7_gram31_run0.bind (run row27758Orientation.signs 32 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a16571946094657461749764736452609250654076207694527392539053607270627591739180919741325076947194976452737591974195407620321052a671947094)) = box27758_7_gram31_run32 := by decide +kernel

private def box27758_7_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram31_run32.bind (run row27758Orientation.signs 32 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a1657194))).map Grid.toRows)
private def box27758_7_gram31_run64 : Option (Grid 12) := box27758_7_gram31_run64Rows.map Grid.ofRows
private theorem box27758_7_gram31_run64_eq : (box27758_7_gram31_run32.bind (run row27758Orientation.signs 32 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a1657194)) = box27758_7_gram31_run64 := by decide +kernel

private theorem box27758_7_gram31_run : box27758_7_gram30_left.bind (run row27758Orientation.signs 96 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a16571946094657461749764736452609250654076207694527392539053607270627591739180919741325076947194976452737591974195407620321052a67194709460946574976473647054859390537591954076207094609497647054905375918491978153414031762061946094705481937591439150919781974195419031) = box27758_7_gram31_run64 :=
  run_from_eq row27758Orientation.signs 32 64 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a16571946094657461749764736452609250654076207694527392539053607270627591739180919741325076947194976452737591974195407620321052a67194709460946574976473647054859390537591954076207094609497647054905375918491978153414031762061946094705481937591439150919781974195419031 box27758_7_gram31_run0_eq (run_from_eq row27758Orientation.signs 32 32 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a16571946094657461749764736452609250654076207694527392539053607270627591739180919741325076947194976452737591974195407620321052a671947094 box27758_7_gram31_run32_eq (box27758_7_gram31_run64_eq))

def box27758_7_gram31 : Tree 12 := .close 96 0x85a6a89686a5869565747632a841a950a450325065407395a165769465746174976452736072a062a061974185417590849032506540762052977395a16571946094657461749764736452609250654076207694527392539053607270627591739180919741325076947194976452737591974195407620321052a67194709460946574976473647054859390537591954076207094609497647054905375918491978153414031762061946094705481937591439150919781974195419031
private theorem box27758_7_gram31_checked : box27758_7_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram31_run (by decide +kernel)

private def box27758_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram30_right.bind (run row27758Orientation.signs 17 0x70547591976476207054709460947584859390535341504140314391509197419541))).map Grid.toRows)
private def box27758_7_gram32_run0 : Option (Grid 12) := box27758_7_gram32_run0Rows.map Grid.ofRows
private theorem box27758_7_gram32_run0_eq : (box27758_7_gram30_right.bind (run row27758Orientation.signs 17 0x70547591976476207054709460947584859390535341504140314391509197419541)) = box27758_7_gram32_run0 := by decide +kernel

private theorem box27758_7_gram32_run : box27758_7_gram30_right.bind (run row27758Orientation.signs 17 0x70547591976476207054709460947584859390535341504140314391509197419541) = box27758_7_gram32_run0 :=
  box27758_7_gram32_run0_eq

private def box27758_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram32_run0 0 0 4 6 (-82163451310876) false).map Grid.toRows)
private def box27758_7_gram32_left : Option (Grid 12) := box27758_7_gram32_leftRows.map Grid.ofRows
private theorem box27758_7_gram32_left_eq : splitChild? row27758Orientation.signs box27758_7_gram32_run0 0 0 4 6 (-82163451310876) false = box27758_7_gram32_left := by decide +kernel

private def box27758_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram32_run0 0 0 4 6 (-82163451310876) true).map Grid.toRows)
private def box27758_7_gram32_right : Option (Grid 12) := box27758_7_gram32_rightRows.map Grid.ofRows
private theorem box27758_7_gram32_right_eq : splitChild? row27758Orientation.signs box27758_7_gram32_run0 0 0 4 6 (-82163451310876) true = box27758_7_gram32_right := by decide +kernel

private def box27758_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram32_left.bind (run row27758Orientation.signs 11 0x70547541719497647620705475417194976476206094))).map Grid.toRows)
private def box27758_7_gram33_run0 : Option (Grid 12) := box27758_7_gram33_run0Rows.map Grid.ofRows
private theorem box27758_7_gram33_run0_eq : (box27758_7_gram32_left.bind (run row27758Orientation.signs 11 0x70547541719497647620705475417194976476206094)) = box27758_7_gram33_run0 := by decide +kernel

private theorem box27758_7_gram33_run : box27758_7_gram32_left.bind (run row27758Orientation.signs 11 0x70547541719497647620705475417194976476206094) = box27758_7_gram33_run0 :=
  box27758_7_gram33_run0_eq

private def box27758_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram33_run0 0 0 1 9 (118977976176447) false).map Grid.toRows)
private def box27758_7_gram33_left : Option (Grid 12) := box27758_7_gram33_leftRows.map Grid.ofRows
private theorem box27758_7_gram33_left_eq : splitChild? row27758Orientation.signs box27758_7_gram33_run0 0 0 1 9 (118977976176447) false = box27758_7_gram33_left := by decide +kernel

private def box27758_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram33_run0 0 0 1 9 (118977976176447) true).map Grid.toRows)
private def box27758_7_gram33_right : Option (Grid 12) := box27758_7_gram33_rightRows.map Grid.ofRows
private theorem box27758_7_gram33_right_eq : splitChild? row27758Orientation.signs box27758_7_gram33_run0 0 0 1 9 (118977976176447) true = box27758_7_gram33_right := by decide +kernel

private def box27758_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram33_left.bind (run row27758Orientation.signs 11 0x40966094905360727641534140316194705443915091))).map Grid.toRows)
private def box27758_7_gram34_run0 : Option (Grid 12) := box27758_7_gram34_run0Rows.map Grid.ofRows
private theorem box27758_7_gram34_run0_eq : (box27758_7_gram33_left.bind (run row27758Orientation.signs 11 0x40966094905360727641534140316194705443915091)) = box27758_7_gram34_run0 := by decide +kernel

private theorem box27758_7_gram34_run : box27758_7_gram33_left.bind (run row27758Orientation.signs 11 0x40966094905360727641534140316194705443915091) = box27758_7_gram34_run0 :=
  box27758_7_gram34_run0_eq

def box27758_7_gram34 : Tree 12 := .close 11 0x40966094905360727641534140316194705443915091
private theorem box27758_7_gram34_checked : box27758_7_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram34_run (by decide +kernel)

private def box27758_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram33_right.bind (run row27758Orientation.signs 26 0x41a5a185a184a841a450a1656574a062a061854140317620a495a165659461946094657470548493819343915091954190317620))).map Grid.toRows)
private def box27758_7_gram35_run0 : Option (Grid 12) := box27758_7_gram35_run0Rows.map Grid.ofRows
private theorem box27758_7_gram35_run0_eq : (box27758_7_gram33_right.bind (run row27758Orientation.signs 26 0x41a5a185a184a841a450a1656574a062a061854140317620a495a165659461946094657470548493819343915091954190317620)) = box27758_7_gram35_run0 := by decide +kernel

private theorem box27758_7_gram35_run : box27758_7_gram33_right.bind (run row27758Orientation.signs 26 0x41a5a185a184a841a450a1656574a062a061854140317620a495a165659461946094657470548493819343915091954190317620) = box27758_7_gram35_run0 :=
  box27758_7_gram35_run0_eq

def box27758_7_gram35 : Tree 12 := .close 26 0x41a5a185a184a841a450a1656574a062a061854140317620a495a165659461946094657470548493819343915091954190317620
private theorem box27758_7_gram35_checked : box27758_7_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram35_run (by decide +kernel)

def box27758_7_gram33 : Tree 12 := .split 11 0x70547541719497647620705475417194976476206094 1 9 (118977976176447) box27758_7_gram34 box27758_7_gram35
private theorem box27758_7_gram33_checked : box27758_7_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram33_run box27758_7_gram33_left_eq box27758_7_gram33_right_eq box27758_7_gram34_checked box27758_7_gram35_checked

private def box27758_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram32_right.bind (run row27758Orientation.signs 13 0x7620321052a67194709452749764759165407620709460949764))).map Grid.toRows)
private def box27758_7_gram36_run0 : Option (Grid 12) := box27758_7_gram36_run0Rows.map Grid.ofRows
private theorem box27758_7_gram36_run0_eq : (box27758_7_gram32_right.bind (run row27758Orientation.signs 13 0x7620321052a67194709452749764759165407620709460949764)) = box27758_7_gram36_run0 := by decide +kernel

private theorem box27758_7_gram36_run : box27758_7_gram32_right.bind (run row27758Orientation.signs 13 0x7620321052a67194709452749764759165407620709460949764) = box27758_7_gram36_run0 :=
  box27758_7_gram36_run0_eq

private def box27758_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram36_run0 0 0 1 9 (118977976176447) false).map Grid.toRows)
private def box27758_7_gram36_left : Option (Grid 12) := box27758_7_gram36_leftRows.map Grid.ofRows
private theorem box27758_7_gram36_left_eq : splitChild? row27758Orientation.signs box27758_7_gram36_run0 0 0 1 9 (118977976176447) false = box27758_7_gram36_left := by decide +kernel

private def box27758_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram36_run0 0 0 1 9 (118977976176447) true).map Grid.toRows)
private def box27758_7_gram36_right : Option (Grid 12) := box27758_7_gram36_rightRows.map Grid.ofRows
private theorem box27758_7_gram36_right_eq : splitChild? row27758Orientation.signs box27758_7_gram36_run0 0 0 1 9 (118977976176447) true = box27758_7_gram36_right := by decide +kernel

private def box27758_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram36_left.bind (run row27758Orientation.signs 32 0x60a5a085a0656574a062763280915091a871a761a06187418490325065407620a895a165719470946094657497647364a1647054859352739053809153414031325076206594639461946094736470548193759143915091974195419031))).map Grid.toRows)
private def box27758_7_gram37_run0 : Option (Grid 12) := box27758_7_gram37_run0Rows.map Grid.ofRows
private theorem box27758_7_gram37_run0_eq : (box27758_7_gram36_left.bind (run row27758Orientation.signs 32 0x60a5a085a0656574a062763280915091a871a761a06187418490325065407620a895a165719470946094657497647364a1647054859352739053809153414031325076206594639461946094736470548193759143915091974195419031)) = box27758_7_gram37_run0 := by decide +kernel

private def box27758_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram37_run0.bind (run row27758Orientation.signs 15 0x60a5a085a0656574a062763280915091a871a761a0618741849032506540))).map Grid.toRows)
private def box27758_7_gram37_run32 : Option (Grid 12) := box27758_7_gram37_run32Rows.map Grid.ofRows
private theorem box27758_7_gram37_run32_eq : (box27758_7_gram37_run0.bind (run row27758Orientation.signs 15 0x60a5a085a0656574a062763280915091a871a761a0618741849032506540)) = box27758_7_gram37_run32 := by decide +kernel

private theorem box27758_7_gram37_run : box27758_7_gram36_left.bind (run row27758Orientation.signs 47 0x60a5a085a0656574a062763280915091a871a761a06187418490325065407620a895a165719470946094657497647364a1647054859352739053809153414031325076206594639461946094736470548193759143915091974195419031) = box27758_7_gram37_run32 :=
  run_from_eq row27758Orientation.signs 32 15 0x60a5a085a0656574a062763280915091a871a761a06187418490325065407620a895a165719470946094657497647364a1647054859352739053809153414031325076206594639461946094736470548193759143915091974195419031 box27758_7_gram37_run0_eq (box27758_7_gram37_run32_eq)

def box27758_7_gram37 : Tree 12 := .close 47 0x60a5a085a0656574a062763280915091a871a761a06187418490325065407620a895a165719470946094657497647364a1647054859352739053809153414031325076206594639461946094736470548193759143915091974195419031
private theorem box27758_7_gram37_checked : box27758_7_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram37_run (by decide +kernel)

private def box27758_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram36_right.bind (run row27758Orientation.signs 29 0x50a660a5a085a084a061a841a4506540a165609485936543a0628091a06153414031a495a1656594639461948193654384914391509195419031))).map Grid.toRows)
private def box27758_7_gram38_run0 : Option (Grid 12) := box27758_7_gram38_run0Rows.map Grid.ofRows
private theorem box27758_7_gram38_run0_eq : (box27758_7_gram36_right.bind (run row27758Orientation.signs 29 0x50a660a5a085a084a061a841a4506540a165609485936543a0628091a06153414031a495a1656594639461948193654384914391509195419031)) = box27758_7_gram38_run0 := by decide +kernel

private theorem box27758_7_gram38_run : box27758_7_gram36_right.bind (run row27758Orientation.signs 29 0x50a660a5a085a084a061a841a4506540a165609485936543a0628091a06153414031a495a1656594639461948193654384914391509195419031) = box27758_7_gram38_run0 :=
  box27758_7_gram38_run0_eq

def box27758_7_gram38 : Tree 12 := .close 29 0x50a660a5a085a084a061a841a4506540a165609485936543a0628091a06153414031a495a1656594639461948193654384914391509195419031
private theorem box27758_7_gram38_checked : box27758_7_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram38_run (by decide +kernel)

def box27758_7_gram36 : Tree 12 := .split 13 0x7620321052a67194709452749764759165407620709460949764 1 9 (118977976176447) box27758_7_gram37 box27758_7_gram38
private theorem box27758_7_gram36_checked : box27758_7_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram36_run box27758_7_gram36_left_eq box27758_7_gram36_right_eq box27758_7_gram37_checked box27758_7_gram38_checked

def box27758_7_gram32 : Tree 12 := .split 17 0x70547591976476207054709460947584859390535341504140314391509197419541 4 6 (-82163451310876) box27758_7_gram33 box27758_7_gram36
private theorem box27758_7_gram32_checked : box27758_7_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram32_run box27758_7_gram32_left_eq box27758_7_gram32_right_eq box27758_7_gram33_checked box27758_7_gram36_checked

def box27758_7_gram30 : Tree 12 := .split 0 0x0 1 9 (109226265707833) box27758_7_gram31 box27758_7_gram32
private theorem box27758_7_gram30_checked : box27758_7_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram30_run box27758_7_gram30_left_eq box27758_7_gram30_right_eq box27758_7_gram31_checked box27758_7_gram32_checked

def box27758_7_gram26 : Tree 12 := .split 3 0x403181934391 4 6 (-93488898500249) box27758_7_gram27 box27758_7_gram30
private theorem box27758_7_gram26_checked : box27758_7_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram26_run box27758_7_gram26_left_eq box27758_7_gram26_right_eq box27758_7_gram27_checked box27758_7_gram30_checked

def box27758_7_gram24 : Tree 12 := .split 0 0x0 1 9 (89722844770605) box27758_7_gram25 box27758_7_gram26
theorem box27758_7_gram24_checked : box27758_7_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram24_run box27758_7_gram24_left_eq box27758_7_gram24_right_eq box27758_7_gram25_checked box27758_7_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
