module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_11_gram50_run : box18909_11_gram49_left.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram49_left :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram49_left

private def box18909_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram49_left 0 0 1 9 (55013483816505) false).map Grid.toRows)
private def box18909_11_gram50_left : Option (Grid 12) := box18909_11_gram50_leftRows.map Grid.ofRows
private theorem box18909_11_gram50_left_eq : splitChild? row18909Orientation.signs box18909_11_gram49_left 0 0 1 9 (55013483816505) false = box18909_11_gram50_left := by decide +kernel

private def box18909_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram49_left 0 0 1 9 (55013483816505) true).map Grid.toRows)
private def box18909_11_gram50_right : Option (Grid 12) := box18909_11_gram50_rightRows.map Grid.ofRows
private theorem box18909_11_gram50_right_eq : splitChild? row18909Orientation.signs box18909_11_gram49_left 0 0 1 9 (55013483816505) true = box18909_11_gram50_right := by decide +kernel

private def box18909_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram50_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_11_gram51_run0 : Option (Grid 12) := box18909_11_gram51_run0Rows.map Grid.ofRows
private theorem box18909_11_gram51_run0_eq : (box18909_11_gram50_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_11_gram51_run0 := by decide +kernel

private theorem box18909_11_gram51_run : box18909_11_gram50_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_11_gram51_run0 :=
  box18909_11_gram51_run0_eq

private def box18909_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram51_run0 0 0 3 9 (-82239524980711) false).map Grid.toRows)
private def box18909_11_gram51_left : Option (Grid 12) := box18909_11_gram51_leftRows.map Grid.ofRows
private theorem box18909_11_gram51_left_eq : splitChild? row18909Orientation.signs box18909_11_gram51_run0 0 0 3 9 (-82239524980711) false = box18909_11_gram51_left := by decide +kernel

private def box18909_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram51_run0 0 0 3 9 (-82239524980711) true).map Grid.toRows)
private def box18909_11_gram51_right : Option (Grid 12) := box18909_11_gram51_rightRows.map Grid.ofRows
private theorem box18909_11_gram51_right_eq : splitChild? row18909Orientation.signs box18909_11_gram51_run0 0 0 3 9 (-82239524980711) true = box18909_11_gram51_right := by decide +kernel

private def box18909_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram51_left.bind (run row18909Orientation.signs 9 0x759150312130321063977193215353919031))).map Grid.toRows)
private def box18909_11_gram52_run0 : Option (Grid 12) := box18909_11_gram52_run0Rows.map Grid.ofRows
private theorem box18909_11_gram52_run0_eq : (box18909_11_gram51_left.bind (run row18909Orientation.signs 9 0x759150312130321063977193215353919031)) = box18909_11_gram52_run0 := by decide +kernel

private theorem box18909_11_gram52_run : box18909_11_gram51_left.bind (run row18909Orientation.signs 9 0x759150312130321063977193215353919031) = box18909_11_gram52_run0 :=
  box18909_11_gram52_run0_eq

private def box18909_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram52_run0 0 0 5 9 (13938951992519) false).map Grid.toRows)
private def box18909_11_gram52_left : Option (Grid 12) := box18909_11_gram52_leftRows.map Grid.ofRows
private theorem box18909_11_gram52_left_eq : splitChild? row18909Orientation.signs box18909_11_gram52_run0 0 0 5 9 (13938951992519) false = box18909_11_gram52_left := by decide +kernel

private def box18909_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram52_run0 0 0 5 9 (13938951992519) true).map Grid.toRows)
private def box18909_11_gram52_right : Option (Grid 12) := box18909_11_gram52_rightRows.map Grid.ofRows
private theorem box18909_11_gram52_right_eq : splitChild? row18909Orientation.signs box18909_11_gram52_run0 0 0 5 9 (13938951992519) true = box18909_11_gram52_right := by decide +kernel

private def box18909_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram52_left.bind (run row18909Orientation.signs 32 0x658385638653653285916591321085b981b9b19821966395b1958195b965986585946184b1839263b16392538143b5626532436143518541213032105496b2962196b9a5869564956195b365859481946493926398539253b5626532854121303210b2962196b9a5639561956152653281946593639263902130321021536092985392532130321021532130321021539051503121303210215354915391))).map Grid.toRows)
private def box18909_11_gram53_run0 : Option (Grid 12) := box18909_11_gram53_run0Rows.map Grid.ofRows
private theorem box18909_11_gram53_run0_eq : (box18909_11_gram52_left.bind (run row18909Orientation.signs 32 0x658385638653653285916591321085b981b9b19821966395b1958195b965986585946184b1839263b16392538143b5626532436143518541213032105496b2962196b9a5869564956195b365859481946493926398539253b5626532854121303210b2962196b9a5639561956152653281946593639263902130321021536092985392532130321021532130321021539051503121303210215354915391)) = box18909_11_gram53_run0 := by decide +kernel

private def box18909_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram53_run0.bind (run row18909Orientation.signs 32 0x658385638653653285916591321085b981b9b19821966395b1958195b965986585946184b1839263b16392538143b5626532436143518541213032105496b2962196b9a5869564956195b365859481946493926398539253b56265328541))).map Grid.toRows)
private def box18909_11_gram53_run32 : Option (Grid 12) := box18909_11_gram53_run32Rows.map Grid.ofRows
private theorem box18909_11_gram53_run32_eq : (box18909_11_gram53_run0.bind (run row18909Orientation.signs 32 0x658385638653653285916591321085b981b9b19821966395b1958195b965986585946184b1839263b16392538143b5626532436143518541213032105496b2962196b9a5869564956195b365859481946493926398539253b56265328541)) = box18909_11_gram53_run32 := by decide +kernel

private def box18909_11_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram53_run32.bind (run row18909Orientation.signs 15 0x658385638653653285916591321085b981b9b19821966395b1958195b965))).map Grid.toRows)
private def box18909_11_gram53_run64 : Option (Grid 12) := box18909_11_gram53_run64Rows.map Grid.ofRows
private theorem box18909_11_gram53_run64_eq : (box18909_11_gram53_run32.bind (run row18909Orientation.signs 15 0x658385638653653285916591321085b981b9b19821966395b1958195b965)) = box18909_11_gram53_run64 := by decide +kernel

private theorem box18909_11_gram53_run : box18909_11_gram52_left.bind (run row18909Orientation.signs 79 0x658385638653653285916591321085b981b9b19821966395b1958195b965986585946184b1839263b16392538143b5626532436143518541213032105496b2962196b9a5869564956195b365859481946493926398539253b5626532854121303210b2962196b9a5639561956152653281946593639263902130321021536092985392532130321021532130321021539051503121303210215354915391) = box18909_11_gram53_run64 :=
  run_from_eq row18909Orientation.signs 32 47 0x658385638653653285916591321085b981b9b19821966395b1958195b965986585946184b1839263b16392538143b5626532436143518541213032105496b2962196b9a5869564956195b365859481946493926398539253b5626532854121303210b2962196b9a5639561956152653281946593639263902130321021536092985392532130321021532130321021539051503121303210215354915391 box18909_11_gram53_run0_eq (run_from_eq row18909Orientation.signs 32 15 0x658385638653653285916591321085b981b9b19821966395b1958195b965986585946184b1839263b16392538143b5626532436143518541213032105496b2962196b9a5869564956195b365859481946493926398539253b56265328541 box18909_11_gram53_run32_eq (box18909_11_gram53_run64_eq))

def box18909_11_gram53 : Tree 12 := .close 79 0x658385638653653285916591321085b981b9b19821966395b1958195b965986585946184b1839263b16392538143b5626532436143518541213032105496b2962196b9a5869564956195b365859481946493926398539253b5626532854121303210b2962196b9a5639561956152653281946593639263902130321021536092985392532130321021532130321021539051503121303210215354915391
private theorem box18909_11_gram53_checked : box18909_11_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram53_run (by decide +kernel)

private def box18909_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram52_right.bind (run row18909Orientation.signs 24 0xa1956052a971a1956593a9716390a1956052a971a1956593a9716390605221303210a195a97575932153905121303210))).map Grid.toRows)
private def box18909_11_gram54_run0 : Option (Grid 12) := box18909_11_gram54_run0Rows.map Grid.ofRows
private theorem box18909_11_gram54_run0_eq : (box18909_11_gram52_right.bind (run row18909Orientation.signs 24 0xa1956052a971a1956593a9716390a1956052a971a1956593a9716390605221303210a195a97575932153905121303210)) = box18909_11_gram54_run0 := by decide +kernel

private theorem box18909_11_gram54_run : box18909_11_gram52_right.bind (run row18909Orientation.signs 24 0xa1956052a971a1956593a9716390a1956052a971a1956593a9716390605221303210a195a97575932153905121303210) = box18909_11_gram54_run0 :=
  box18909_11_gram54_run0_eq

private def box18909_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram54_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram54_left : Option (Grid 12) := box18909_11_gram54_leftRows.map Grid.ofRows
private theorem box18909_11_gram54_left_eq : splitChild? row18909Orientation.signs box18909_11_gram54_run0 0 0 1 9 (40254727110801) false = box18909_11_gram54_left := by decide +kernel

private def box18909_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram54_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram54_right : Option (Grid 12) := box18909_11_gram54_rightRows.map Grid.ofRows
private theorem box18909_11_gram54_right_eq : splitChild? row18909Orientation.signs box18909_11_gram54_run0 0 0 1 9 (40254727110801) true = box18909_11_gram54_right := by decide +kernel

private def box18909_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram54_left.bind (run row18909Orientation.signs 32 0x658365328591321086ba85a9a6b8a8b62196a89586956395986592536532a691a971a671984021303210219686956395a195619585949853925361526532a97140518541639021303210a19561946593719321538143549153914391a971905190316390))).map Grid.toRows)
private def box18909_11_gram55_run0 : Option (Grid 12) := box18909_11_gram55_run0Rows.map Grid.ofRows
private theorem box18909_11_gram55_run0_eq : (box18909_11_gram54_left.bind (run row18909Orientation.signs 32 0x658365328591321086ba85a9a6b8a8b62196a89586956395986592536532a691a971a671984021303210219686956395a195619585949853925361526532a97140518541639021303210a19561946593719321538143549153914391a971905190316390)) = box18909_11_gram55_run0 := by decide +kernel

private def box18909_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram55_run0.bind (run row18909Orientation.signs 18 0x658365328591321086ba85a9a6b8a8b62196a89586956395986592536532a691a971a671))).map Grid.toRows)
private def box18909_11_gram55_run32 : Option (Grid 12) := box18909_11_gram55_run32Rows.map Grid.ofRows
private theorem box18909_11_gram55_run32_eq : (box18909_11_gram55_run0.bind (run row18909Orientation.signs 18 0x658365328591321086ba85a9a6b8a8b62196a89586956395986592536532a691a971a671)) = box18909_11_gram55_run32 := by decide +kernel

private theorem box18909_11_gram55_run : box18909_11_gram54_left.bind (run row18909Orientation.signs 50 0x658365328591321086ba85a9a6b8a8b62196a89586956395986592536532a691a971a671984021303210219686956395a195619585949853925361526532a97140518541639021303210a19561946593719321538143549153914391a971905190316390) = box18909_11_gram55_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0x658365328591321086ba85a9a6b8a8b62196a89586956395986592536532a691a971a671984021303210219686956395a195619585949853925361526532a97140518541639021303210a19561946593719321538143549153914391a971905190316390 box18909_11_gram55_run0_eq (box18909_11_gram55_run32_eq)

def box18909_11_gram55 : Tree 12 := .close 50 0x658365328591321086ba85a9a6b8a8b62196a89586956395986592536532a691a971a671984021303210219686956395a195619585949853925361526532a97140518541639021303210a19561946593719321538143549153914391a971905190316390
private theorem box18909_11_gram55_checked : box18909_11_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram55_run (by decide +kernel)

private def box18909_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram54_right.bind (run row18909Orientation.signs 15 0x219661956194645392536152653243914351213032106593215354915391))).map Grid.toRows)
private def box18909_11_gram56_run0 : Option (Grid 12) := box18909_11_gram56_run0Rows.map Grid.ofRows
private theorem box18909_11_gram56_run0_eq : (box18909_11_gram54_right.bind (run row18909Orientation.signs 15 0x219661956194645392536152653243914351213032106593215354915391)) = box18909_11_gram56_run0 := by decide +kernel

private theorem box18909_11_gram56_run : box18909_11_gram54_right.bind (run row18909Orientation.signs 15 0x219661956194645392536152653243914351213032106593215354915391) = box18909_11_gram56_run0 :=
  box18909_11_gram56_run0_eq

def box18909_11_gram56 : Tree 12 := .close 15 0x219661956194645392536152653243914351213032106593215354915391
private theorem box18909_11_gram56_checked : box18909_11_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram56_run (by decide +kernel)

def box18909_11_gram54 : Tree 12 := .split 24 0xa1956052a971a1956593a9716390a1956052a971a1956593a9716390605221303210a195a97575932153905121303210 1 9 (40254727110801) box18909_11_gram55 box18909_11_gram56
private theorem box18909_11_gram54_checked : box18909_11_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram54_run box18909_11_gram54_left_eq box18909_11_gram54_right_eq box18909_11_gram55_checked box18909_11_gram56_checked

def box18909_11_gram52 : Tree 12 := .split 9 0x759150312130321063977193215353919031 5 9 (13938951992519) box18909_11_gram53 box18909_11_gram54
private theorem box18909_11_gram52_checked : box18909_11_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram52_run box18909_11_gram52_left_eq box18909_11_gram52_right_eq box18909_11_gram53_checked box18909_11_gram54_checked

private def box18909_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram51_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_11_gram57_run0 : Option (Grid 12) := box18909_11_gram57_run0Rows.map Grid.ofRows
private theorem box18909_11_gram57_run0_eq : (box18909_11_gram51_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_11_gram57_run0 := by decide +kernel

private theorem box18909_11_gram57_run : box18909_11_gram51_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_11_gram57_run0 :=
  box18909_11_gram57_run0_eq

private def box18909_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram57_run0 0 0 5 9 (13938951992519) false).map Grid.toRows)
private def box18909_11_gram57_left : Option (Grid 12) := box18909_11_gram57_leftRows.map Grid.ofRows
private theorem box18909_11_gram57_left_eq : splitChild? row18909Orientation.signs box18909_11_gram57_run0 0 0 5 9 (13938951992519) false = box18909_11_gram57_left := by decide +kernel

private def box18909_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram57_run0 0 0 5 9 (13938951992519) true).map Grid.toRows)
private def box18909_11_gram57_right : Option (Grid 12) := box18909_11_gram57_rightRows.map Grid.ofRows
private theorem box18909_11_gram57_right_eq : splitChild? row18909Orientation.signs box18909_11_gram57_run0 0 0 5 9 (13938951992519) true = box18909_11_gram57_right := by decide +kernel

private def box18909_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram57_left.bind (run row18909Orientation.signs 29 0x21536172769121303210729692537253215361727691213032102153617276912130321072967693619372532153639263906092759392535391))).map Grid.toRows)
private def box18909_11_gram58_run0 : Option (Grid 12) := box18909_11_gram58_run0Rows.map Grid.ofRows
private theorem box18909_11_gram58_run0_eq : (box18909_11_gram57_left.bind (run row18909Orientation.signs 29 0x21536172769121303210729692537253215361727691213032102153617276912130321072967693619372532153639263906092759392535391)) = box18909_11_gram58_run0 := by decide +kernel

private theorem box18909_11_gram58_run : box18909_11_gram57_left.bind (run row18909Orientation.signs 29 0x21536172769121303210729692537253215361727691213032102153617276912130321072967693619372532153639263906092759392535391) = box18909_11_gram58_run0 :=
  box18909_11_gram58_run0_eq

private def box18909_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram58_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram58_left : Option (Grid 12) := box18909_11_gram58_leftRows.map Grid.ofRows
private theorem box18909_11_gram58_left_eq : splitChild? row18909Orientation.signs box18909_11_gram58_run0 0 0 1 9 (40254727110801) false = box18909_11_gram58_left := by decide +kernel

private def box18909_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram58_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram58_right : Option (Grid 12) := box18909_11_gram58_rightRows.map Grid.ofRows
private theorem box18909_11_gram58_right_eq : splitChild? row18909Orientation.signs box18909_11_gram58_run0 0 0 1 9 (40254727110801) true = box18909_11_gram58_right := by decide +kernel

private def box18909_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram58_left.bind (run row18909Orientation.signs 32 0xb98698b58695b985b965986585948593b56298326532823121303210b5985496b29682962196b9866395619598659253653285418640213032102196869564956195867585948194879398539253653260327691649185419840213032102196639561958194985365326591405185415031213032102196619581946194719398536532759165915491539190313210))).map Grid.toRows)
private def box18909_11_gram59_run0 : Option (Grid 12) := box18909_11_gram59_run0Rows.map Grid.ofRows
private theorem box18909_11_gram59_run0_eq : (box18909_11_gram58_left.bind (run row18909Orientation.signs 32 0xb98698b58695b985b965986585948593b56298326532823121303210b5985496b29682962196b9866395619598659253653285418640213032102196869564956195867585948194879398539253653260327691649185419840213032102196639561958194985365326591405185415031213032102196619581946194719398536532759165915491539190313210)) = box18909_11_gram59_run0 := by decide +kernel

private def box18909_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram59_run0.bind (run row18909Orientation.signs 32 0xb98698b58695b985b965986585948593b56298326532823121303210b5985496b29682962196b98663956195986592536532854186402130321021968695649561958675859481948793985392536532))).map Grid.toRows)
private def box18909_11_gram59_run32 : Option (Grid 12) := box18909_11_gram59_run32Rows.map Grid.ofRows
private theorem box18909_11_gram59_run32_eq : (box18909_11_gram59_run0.bind (run row18909Orientation.signs 32 0xb98698b58695b985b965986585948593b56298326532823121303210b5985496b29682962196b98663956195986592536532854186402130321021968695649561958675859481948793985392536532)) = box18909_11_gram59_run32 := by decide +kernel

private def box18909_11_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram59_run32.bind (run row18909Orientation.signs 8 0xb98698b58695b985b965986585948593))).map Grid.toRows)
private def box18909_11_gram59_run64 : Option (Grid 12) := box18909_11_gram59_run64Rows.map Grid.ofRows
private theorem box18909_11_gram59_run64_eq : (box18909_11_gram59_run32.bind (run row18909Orientation.signs 8 0xb98698b58695b985b965986585948593)) = box18909_11_gram59_run64 := by decide +kernel

private theorem box18909_11_gram59_run : box18909_11_gram58_left.bind (run row18909Orientation.signs 72 0xb98698b58695b985b965986585948593b56298326532823121303210b5985496b29682962196b9866395619598659253653285418640213032102196869564956195867585948194879398539253653260327691649185419840213032102196639561958194985365326591405185415031213032102196619581946194719398536532759165915491539190313210) = box18909_11_gram59_run64 :=
  run_from_eq row18909Orientation.signs 32 40 0xb98698b58695b985b965986585948593b56298326532823121303210b5985496b29682962196b9866395619598659253653285418640213032102196869564956195867585948194879398539253653260327691649185419840213032102196639561958194985365326591405185415031213032102196619581946194719398536532759165915491539190313210 box18909_11_gram59_run0_eq (run_from_eq row18909Orientation.signs 32 8 0xb98698b58695b985b965986585948593b56298326532823121303210b5985496b29682962196b98663956195986592536532854186402130321021968695649561958675859481948793985392536532 box18909_11_gram59_run32_eq (box18909_11_gram59_run64_eq))

def box18909_11_gram59 : Tree 12 := .close 72 0xb98698b58695b985b965986585948593b56298326532823121303210b5985496b29682962196b9866395619598659253653285418640213032102196869564956195867585948194879398539253653260327691649185419840213032102196639561958194985365326591405185415031213032102196619581946194719398536532759165915491539190313210
private theorem box18909_11_gram59_checked : box18909_11_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram59_run (by decide +kernel)

private def box18909_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram58_right.bind (run row18909Orientation.signs 11 0x65326591639132102196619464936172635276916591))).map Grid.toRows)
private def box18909_11_gram60_run0 : Option (Grid 12) := box18909_11_gram60_run0Rows.map Grid.ofRows
private theorem box18909_11_gram60_run0_eq : (box18909_11_gram58_right.bind (run row18909Orientation.signs 11 0x65326591639132102196619464936172635276916591)) = box18909_11_gram60_run0 := by decide +kernel

private theorem box18909_11_gram60_run : box18909_11_gram58_right.bind (run row18909Orientation.signs 11 0x65326591639132102196619464936172635276916591) = box18909_11_gram60_run0 :=
  box18909_11_gram60_run0_eq

def box18909_11_gram60 : Tree 12 := .close 11 0x65326591639132102196619464936172635276916591
private theorem box18909_11_gram60_checked : box18909_11_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram60_run (by decide +kernel)

def box18909_11_gram58 : Tree 12 := .split 29 0x21536172769121303210729692537253215361727691213032102153617276912130321072967693619372532153639263906092759392535391 1 9 (40254727110801) box18909_11_gram59 box18909_11_gram60
private theorem box18909_11_gram58_checked : box18909_11_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram58_run box18909_11_gram58_left_eq box18909_11_gram58_right_eq box18909_11_gram59_checked box18909_11_gram60_checked

private theorem box18909_11_gram61_run : box18909_11_gram57_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram57_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram57_right

private def box18909_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram57_right 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram61_left : Option (Grid 12) := box18909_11_gram61_leftRows.map Grid.ofRows
private theorem box18909_11_gram61_left_eq : splitChild? row18909Orientation.signs box18909_11_gram57_right 0 0 1 9 (40254727110801) false = box18909_11_gram61_left := by decide +kernel

private def box18909_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram57_right 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram61_right : Option (Grid 12) := box18909_11_gram61_rightRows.map Grid.ofRows
private theorem box18909_11_gram61_right_eq : splitChild? row18909Orientation.signs box18909_11_gram57_right 0 0 1 9 (40254727110801) true = box18909_11_gram61_right := by decide +kernel

private def box18909_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram61_left.bind (run row18909Orientation.signs 32 0x8193986281328231213081203210829621969853925385418631823186509840854021303210219663958194985392536172653260327691405185415021213032107296219663956195819472939853925361526532854121303210819465932153639272919251905150316390213032106194719398539253215354915391))).map Grid.toRows)
private def box18909_11_gram62_run0 : Option (Grid 12) := box18909_11_gram62_run0Rows.map Grid.ofRows
private theorem box18909_11_gram62_run0_eq : (box18909_11_gram61_left.bind (run row18909Orientation.signs 32 0x8193986281328231213081203210829621969853925385418631823186509840854021303210219663958194985392536172653260327691405185415021213032107296219663956195819472939853925361526532854121303210819465932153639272919251905150316390213032106194719398539253215354915391)) = box18909_11_gram62_run0 := by decide +kernel

private def box18909_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram62_run0.bind (run row18909Orientation.signs 32 0x81939862813282312130812032108296219698539253854186318231865098408540213032102196639581949853925361726532603276914051854150212130))).map Grid.toRows)
private def box18909_11_gram62_run32 : Option (Grid 12) := box18909_11_gram62_run32Rows.map Grid.ofRows
private theorem box18909_11_gram62_run32_eq : (box18909_11_gram62_run0.bind (run row18909Orientation.signs 32 0x81939862813282312130812032108296219698539253854186318231865098408540213032102196639581949853925361726532603276914051854150212130)) = box18909_11_gram62_run32 := by decide +kernel

private theorem box18909_11_gram62_run : box18909_11_gram61_left.bind (run row18909Orientation.signs 64 0x8193986281328231213081203210829621969853925385418631823186509840854021303210219663958194985392536172653260327691405185415021213032107296219663956195819472939853925361526532854121303210819465932153639272919251905150316390213032106194719398539253215354915391) = box18909_11_gram62_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x8193986281328231213081203210829621969853925385418631823186509840854021303210219663958194985392536172653260327691405185415021213032107296219663956195819472939853925361526532854121303210819465932153639272919251905150316390213032106194719398539253215354915391 box18909_11_gram62_run0_eq (box18909_11_gram62_run32_eq)

def box18909_11_gram62 : Tree 12 := .close 64 0x8193986281328231213081203210829621969853925385418631823186509840854021303210219663958194985392536172653260327691405185415021213032107296219663956195819472939853925361526532854121303210819465932153639272919251905150316390213032106194719398539253215354915391
private theorem box18909_11_gram62_checked : box18909_11_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram62_run (by decide +kernel)

private def box18909_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram61_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051))).map Grid.toRows)
private def box18909_11_gram63_run0 : Option (Grid 12) := box18909_11_gram63_run0Rows.map Grid.ofRows
private theorem box18909_11_gram63_run0_eq : (box18909_11_gram61_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051)) = box18909_11_gram63_run0 := by decide +kernel

private theorem box18909_11_gram63_run : box18909_11_gram61_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051) = box18909_11_gram63_run0 :=
  box18909_11_gram63_run0_eq

def box18909_11_gram63 : Tree 12 := .close 17 0x31202196619561526532639161946593649363924391639043959253549153919051
private theorem box18909_11_gram63_checked : box18909_11_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram63_run (by decide +kernel)

def box18909_11_gram61 : Tree 12 := .split 0 0x0 1 9 (40254727110801) box18909_11_gram62 box18909_11_gram63
private theorem box18909_11_gram61_checked : box18909_11_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram61_run box18909_11_gram61_left_eq box18909_11_gram61_right_eq box18909_11_gram62_checked box18909_11_gram63_checked

def box18909_11_gram57 : Tree 12 := .split 1 0x9031 5 9 (13938951992519) box18909_11_gram58 box18909_11_gram61
private theorem box18909_11_gram57_checked : box18909_11_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram57_run box18909_11_gram57_left_eq box18909_11_gram57_right_eq box18909_11_gram58_checked box18909_11_gram61_checked

def box18909_11_gram51 : Tree 12 := .split 1 0x6194 3 9 (-82239524980711) box18909_11_gram52 box18909_11_gram57
private theorem box18909_11_gram51_checked : box18909_11_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram51_run box18909_11_gram51_left_eq box18909_11_gram51_right_eq box18909_11_gram52_checked box18909_11_gram57_checked

private def box18909_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram50_right.bind (run row18909Orientation.signs 8 0x21532130321021536052503153919351))).map Grid.toRows)
private def box18909_11_gram64_run0 : Option (Grid 12) := box18909_11_gram64_run0Rows.map Grid.ofRows
private theorem box18909_11_gram64_run0_eq : (box18909_11_gram50_right.bind (run row18909Orientation.signs 8 0x21532130321021536052503153919351)) = box18909_11_gram64_run0 := by decide +kernel

private theorem box18909_11_gram64_run : box18909_11_gram50_right.bind (run row18909Orientation.signs 8 0x21532130321021536052503153919351) = box18909_11_gram64_run0 :=
  box18909_11_gram64_run0_eq

private def box18909_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram64_run0 0 0 5 9 (13938951992519) false).map Grid.toRows)
private def box18909_11_gram64_left : Option (Grid 12) := box18909_11_gram64_leftRows.map Grid.ofRows
private theorem box18909_11_gram64_left_eq : splitChild? row18909Orientation.signs box18909_11_gram64_run0 0 0 5 9 (13938951992519) false = box18909_11_gram64_left := by decide +kernel

private def box18909_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram64_run0 0 0 5 9 (13938951992519) true).map Grid.toRows)
private def box18909_11_gram64_right : Option (Grid 12) := box18909_11_gram64_rightRows.map Grid.ofRows
private theorem box18909_11_gram64_right_eq : splitChild? row18909Orientation.signs box18909_11_gram64_run0 0 0 5 9 (13938951992519) true = box18909_11_gram64_right := by decide +kernel

private def box18909_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram64_left.bind (run row18909Orientation.signs 16 0x6532639132106594619464936392435154316390439592535491539193519051))).map Grid.toRows)
private def box18909_11_gram65_run0 : Option (Grid 12) := box18909_11_gram65_run0Rows.map Grid.ofRows
private theorem box18909_11_gram65_run0_eq : (box18909_11_gram64_left.bind (run row18909Orientation.signs 16 0x6532639132106594619464936392435154316390439592535491539193519051)) = box18909_11_gram65_run0 := by decide +kernel

private theorem box18909_11_gram65_run : box18909_11_gram64_left.bind (run row18909Orientation.signs 16 0x6532639132106594619464936392435154316390439592535491539193519051) = box18909_11_gram65_run0 :=
  box18909_11_gram65_run0_eq

def box18909_11_gram65 : Tree 12 := .close 16 0x6532639132106594619464936392435154316390439592535491539193519051
private theorem box18909_11_gram65_checked : box18909_11_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram65_run (by decide +kernel)

private def box18909_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram64_right.bind (run row18909Orientation.signs 22 0x9165659461946453615265326391619465936493639263903210439560924351925321535491905121303210))).map Grid.toRows)
private def box18909_11_gram66_run0 : Option (Grid 12) := box18909_11_gram66_run0Rows.map Grid.ofRows
private theorem box18909_11_gram66_run0_eq : (box18909_11_gram64_right.bind (run row18909Orientation.signs 22 0x9165659461946453615265326391619465936493639263903210439560924351925321535491905121303210)) = box18909_11_gram66_run0 := by decide +kernel

private theorem box18909_11_gram66_run : box18909_11_gram64_right.bind (run row18909Orientation.signs 22 0x9165659461946453615265326391619465936493639263903210439560924351925321535491905121303210) = box18909_11_gram66_run0 :=
  box18909_11_gram66_run0_eq

def box18909_11_gram66 : Tree 12 := .close 22 0x9165659461946453615265326391619465936493639263903210439560924351925321535491905121303210
private theorem box18909_11_gram66_checked : box18909_11_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram66_run (by decide +kernel)

def box18909_11_gram64 : Tree 12 := .split 8 0x21532130321021536052503153919351 5 9 (13938951992519) box18909_11_gram65 box18909_11_gram66
private theorem box18909_11_gram64_checked : box18909_11_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram64_run box18909_11_gram64_left_eq box18909_11_gram64_right_eq box18909_11_gram65_checked box18909_11_gram66_checked

def box18909_11_gram50 : Tree 12 := .split 0 0x0 1 9 (55013483816505) box18909_11_gram51 box18909_11_gram64
theorem box18909_11_gram50_checked : box18909_11_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram50_run box18909_11_gram50_left_eq box18909_11_gram50_right_eq box18909_11_gram51_checked box18909_11_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
