module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram675_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210217332102173a072547143717031))).map Grid.toRows)
private def box27686_1_gram693_run0 : Option (Grid 12) := box27686_1_gram693_run0Rows.map Grid.ofRows
private theorem box27686_1_gram693_run0_eq : (box27686_1_gram675_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210217332102173a072547143717031)) = box27686_1_gram693_run0 := by decide +kernel

private theorem box27686_1_gram693_run : box27686_1_gram675_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210217332102173a072547143717031) = box27686_1_gram693_run0 :=
  box27686_1_gram693_run0_eq

private def box27686_1_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram693_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram693_left : Option (Grid 12) := box27686_1_gram693_leftRows.map Grid.ofRows
private theorem box27686_1_gram693_left_eq : splitChild? row27686Orientation.signs box27686_1_gram693_run0 0 0 1 10 (132902723294452) false = box27686_1_gram693_left := by decide +kernel

private def box27686_1_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram693_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram693_right : Option (Grid 12) := box27686_1_gram693_rightRows.map Grid.ofRows
private theorem box27686_1_gram693_right_eq : splitChild? row27686Orientation.signs box27686_1_gram693_run0 0 0 1 10 (132902723294452) true = box27686_1_gram693_right := by decide +kernel

private def box27686_1_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram693_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_1_gram694_run0 : Option (Grid 12) := box27686_1_gram694_run0Rows.map Grid.ofRows
private theorem box27686_1_gram694_run0_eq : (box27686_1_gram693_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_1_gram694_run0 := by decide +kernel

private theorem box27686_1_gram694_run : box27686_1_gram693_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_1_gram694_run0 :=
  box27686_1_gram694_run0_eq

private def box27686_1_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram694_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram694_left : Option (Grid 12) := box27686_1_gram694_leftRows.map Grid.ofRows
private theorem box27686_1_gram694_left_eq : splitChild? row27686Orientation.signs box27686_1_gram694_run0 0 0 3 7 (70578587032875) false = box27686_1_gram694_left := by decide +kernel

private def box27686_1_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram694_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram694_right : Option (Grid 12) := box27686_1_gram694_rightRows.map Grid.ofRows
private theorem box27686_1_gram694_right_eq : splitChild? row27686Orientation.signs box27686_1_gram694_run0 0 0 3 7 (70578587032875) true = box27686_1_gram694_right := by decide +kernel

private def box27686_1_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram694_left.bind (run row27686Orientation.signs 32 0x86416431649096b863a884a743a798b6a675617587a375a3817387a2a382a372873286715371826164514031a621602198409640321084a743a7617587a375a382a380a3a2738173a073a382a372a07287326471826164514031602161a5a27382737032a671867176212130321043a7617576212130321061a5a6537653635287a121306320321087a3527321736072a37153717031))).map Grid.toRows)
private def box27686_1_gram695_run0 : Option (Grid 12) := box27686_1_gram695_run0Rows.map Grid.ofRows
private theorem box27686_1_gram695_run0_eq : (box27686_1_gram694_left.bind (run row27686Orientation.signs 32 0x86416431649096b863a884a743a798b6a675617587a375a3817387a2a382a372873286715371826164514031a621602198409640321084a743a7617587a375a382a380a3a2738173a073a382a372a07287326471826164514031602161a5a27382737032a671867176212130321043a7617576212130321061a5a6537653635287a121306320321087a3527321736072a37153717031)) = box27686_1_gram695_run0 := by decide +kernel

private def box27686_1_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram695_run0.bind (run row27686Orientation.signs 32 0x86416431649096b863a884a743a798b6a675617587a375a3817387a2a382a372873286715371826164514031a621602198409640321084a743a7617587a375a382a380a3a2738173a073a382a372a072873264718261))).map Grid.toRows)
private def box27686_1_gram695_run32 : Option (Grid 12) := box27686_1_gram695_run32Rows.map Grid.ofRows
private theorem box27686_1_gram695_run32_eq : (box27686_1_gram695_run0.bind (run row27686Orientation.signs 32 0x86416431649096b863a884a743a798b6a675617587a375a3817387a2a382a372873286715371826164514031a621602198409640321084a743a7617587a375a382a380a3a2738173a073a382a372a072873264718261)) = box27686_1_gram695_run32 := by decide +kernel

private def box27686_1_gram695_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram695_run32.bind (run row27686Orientation.signs 11 0x86416431649096b863a884a743a798b6a675617587a3))).map Grid.toRows)
private def box27686_1_gram695_run64 : Option (Grid 12) := box27686_1_gram695_run64Rows.map Grid.ofRows
private theorem box27686_1_gram695_run64_eq : (box27686_1_gram695_run32.bind (run row27686Orientation.signs 11 0x86416431649096b863a884a743a798b6a675617587a3)) = box27686_1_gram695_run64 := by decide +kernel

private theorem box27686_1_gram695_run : box27686_1_gram694_left.bind (run row27686Orientation.signs 75 0x86416431649096b863a884a743a798b6a675617587a375a3817387a2a382a372873286715371826164514031a621602198409640321084a743a7617587a375a382a380a3a2738173a073a382a372a07287326471826164514031602161a5a27382737032a671867176212130321043a7617576212130321061a5a6537653635287a121306320321087a3527321736072a37153717031) = box27686_1_gram695_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x86416431649096b863a884a743a798b6a675617587a375a3817387a2a382a372873286715371826164514031a621602198409640321084a743a7617587a375a382a380a3a2738173a073a382a372a07287326471826164514031602161a5a27382737032a671867176212130321043a7617576212130321061a5a6537653635287a121306320321087a3527321736072a37153717031 box27686_1_gram695_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x86416431649096b863a884a743a798b6a675617587a375a3817387a2a382a372873286715371826164514031a621602198409640321084a743a7617587a375a382a380a3a2738173a073a382a372a072873264718261 box27686_1_gram695_run32_eq (box27686_1_gram695_run64_eq))

def box27686_1_gram695 : Tree 12 := .close 75 0x86416431649096b863a884a743a798b6a675617587a375a3817387a2a382a372873286715371826164514031a621602198409640321084a743a7617587a375a382a380a3a2738173a073a382a372a07287326471826164514031602161a5a27382737032a671867176212130321043a7617576212130321061a5a6537653635287a121306320321087a3527321736072a37153717031
private theorem box27686_1_gram695_checked : box27686_1_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram695_run (by decide +kernel)

private def box27686_1_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram694_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371))).map Grid.toRows)
private def box27686_1_gram696_run0 : Option (Grid 12) := box27686_1_gram696_run0Rows.map Grid.ofRows
private theorem box27686_1_gram696_run0_eq : (box27686_1_gram694_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371)) = box27686_1_gram696_run0 := by decide +kernel

private theorem box27686_1_gram696_run : box27686_1_gram694_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371) = box27686_1_gram696_run0 :=
  box27686_1_gram696_run0_eq

private def box27686_1_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram696_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram696_left : Option (Grid 12) := box27686_1_gram696_leftRows.map Grid.ofRows
private theorem box27686_1_gram696_left_eq : splitChild? row27686Orientation.signs box27686_1_gram696_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram696_left := by decide +kernel

private def box27686_1_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram696_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram696_right : Option (Grid 12) := box27686_1_gram696_rightRows.map Grid.ofRows
private theorem box27686_1_gram696_right_eq : splitChild? row27686Orientation.signs box27686_1_gram696_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram696_right := by decide +kernel

private def box27686_1_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram696_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273967186717621984061a584938173a62184a0984061a580739753a65376539543a0726352547153719541534197314031632084a787a3a2735273a0739143607287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_1_gram697_run0 : Option (Grid 12) := box27686_1_gram697_run0Rows.map Grid.ofRows
private theorem box27686_1_gram697_run0_eq : (box27686_1_gram696_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273967186717621984061a584938173a62184a0984061a580739753a65376539543a0726352547153719541534197314031632084a787a3a2735273a0739143607287a175a1a4715471a371537143717031)) = box27686_1_gram697_run0 := by decide +kernel

private def box27686_1_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram697_run0.bind (run row27686Orientation.signs 15 0x826186b996b898b6617581938273967186717621984061a584938173a621))).map Grid.toRows)
private def box27686_1_gram697_run32 : Option (Grid 12) := box27686_1_gram697_run32Rows.map Grid.ofRows
private theorem box27686_1_gram697_run32_eq : (box27686_1_gram697_run0.bind (run row27686Orientation.signs 15 0x826186b996b898b6617581938273967186717621984061a584938173a621)) = box27686_1_gram697_run32 := by decide +kernel

private theorem box27686_1_gram697_run : box27686_1_gram696_left.bind (run row27686Orientation.signs 47 0x826186b996b898b6617581938273967186717621984061a584938173a62184a0984061a580739753a65376539543a0726352547153719541534197314031632084a787a3a2735273a0739143607287a175a1a4715471a371537143717031) = box27686_1_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b898b6617581938273967186717621984061a584938173a62184a0984061a580739753a65376539543a0726352547153719541534197314031632084a787a3a2735273a0739143607287a175a1a4715471a371537143717031 box27686_1_gram697_run0_eq (box27686_1_gram697_run32_eq)

def box27686_1_gram697 : Tree 12 := .close 47 0x826186b996b898b6617581938273967186717621984061a584938173a62184a0984061a580739753a65376539543a0726352547153719541534197314031632084a787a3a2735273a0739143607287a175a1a4715471a371537143717031
private theorem box27686_1_gram697_checked : box27686_1_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram696_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram697_run (by decide +kernel)

private def box27686_1_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram696_right.bind (run row27686Orientation.signs 32 0x2186817686a5617587a385a375a382a38573a2738173a382a3728732a6718261862176216175a27382738173a37276212130321061a587a3a6537653a3726352213063203210a27352732173607287a175a1a3715371))).map Grid.toRows)
private def box27686_1_gram698_run0 : Option (Grid 12) := box27686_1_gram698_run0Rows.map Grid.ofRows
private theorem box27686_1_gram698_run0_eq : (box27686_1_gram696_right.bind (run row27686Orientation.signs 32 0x2186817686a5617587a385a375a382a38573a2738173a382a3728732a6718261862176216175a27382738173a37276212130321061a587a3a6537653a3726352213063203210a27352732173607287a175a1a3715371)) = box27686_1_gram698_run0 := by decide +kernel

private def box27686_1_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram698_run0.bind (run row27686Orientation.signs 11 0x2186817686a5617587a385a375a382a38573a2738173))).map Grid.toRows)
private def box27686_1_gram698_run32 : Option (Grid 12) := box27686_1_gram698_run32Rows.map Grid.ofRows
private theorem box27686_1_gram698_run32_eq : (box27686_1_gram698_run0.bind (run row27686Orientation.signs 11 0x2186817686a5617587a385a375a382a38573a2738173)) = box27686_1_gram698_run32 := by decide +kernel

private theorem box27686_1_gram698_run : box27686_1_gram696_right.bind (run row27686Orientation.signs 43 0x2186817686a5617587a385a375a382a38573a2738173a382a3728732a6718261862176216175a27382738173a37276212130321061a587a3a6537653a3726352213063203210a27352732173607287a175a1a3715371) = box27686_1_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x2186817686a5617587a385a375a382a38573a2738173a382a3728732a6718261862176216175a27382738173a37276212130321061a587a3a6537653a3726352213063203210a27352732173607287a175a1a3715371 box27686_1_gram698_run0_eq (box27686_1_gram698_run32_eq)

def box27686_1_gram698 : Tree 12 := .close 43 0x2186817686a5617587a385a375a382a38573a2738173a382a3728732a6718261862176216175a27382738173a37276212130321061a587a3a6537653a3726352213063203210a27352732173607287a175a1a3715371
private theorem box27686_1_gram698_checked : box27686_1_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram696_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram698_run (by decide +kernel)

def box27686_1_gram696 : Tree 12 := .split 5 0x2130321043a72173a371 1 7 (-26020829667961) box27686_1_gram697 box27686_1_gram698
private theorem box27686_1_gram696_checked : box27686_1_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram694_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram696_run box27686_1_gram696_left_eq box27686_1_gram696_right_eq box27686_1_gram697_checked box27686_1_gram698_checked

def box27686_1_gram694 : Tree 12 := .split 3 0x75a154a1a471 3 7 (70578587032875) box27686_1_gram695 box27686_1_gram696
private theorem box27686_1_gram694_checked : box27686_1_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram693_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram694_run box27686_1_gram694_left_eq box27686_1_gram694_right_eq box27686_1_gram695_checked box27686_1_gram696_checked

private def box27686_1_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram693_right.bind (run row27686Orientation.signs 32 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130321084a721a761a5647587a382a380a3a27380a2a382a372a671647182616451a0318621762160212130321021a76175a2738273a37276212130321021a761a587a3a27376a2a3726372a6212130321021a761a5a273a372a6212130321021a7a273a372537140312130321043a782a721a761a5a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_1_gram699_run0 : Option (Grid 12) := box27686_1_gram699_run0Rows.map Grid.ofRows
private theorem box27686_1_gram699_run0_eq : (box27686_1_gram693_right.bind (run row27686Orientation.signs 32 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130321084a721a761a5647587a382a380a3a27380a2a382a372a671647182616451a0318621762160212130321021a76175a2738273a37276212130321021a761a587a3a27376a2a3726372a6212130321021a761a5a273a372a6212130321021a7a273a372537140312130321043a782a721a761a5a27387a175a154a1a471a371)) = box27686_1_gram699_run0 := by decide +kernel

private def box27686_1_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram699_run0.bind (run row27686Orientation.signs 32 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130321084a721a761a5647587a382a380a3a27380a2a382a372a671647182616451a0318621762160212130321021a76175a2738273a37276212130321021a761a5))).map Grid.toRows)
private def box27686_1_gram699_run32 : Option (Grid 12) := box27686_1_gram699_run32Rows.map Grid.ofRows
private theorem box27686_1_gram699_run32_eq : (box27686_1_gram699_run0.bind (run row27686Orientation.signs 32 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130321084a721a761a5647587a382a380a3a27380a2a382a372a671647182616451a0318621762160212130321021a76175a2738273a37276212130321021a761a5)) = box27686_1_gram699_run32 := by decide +kernel

private def box27686_1_gram699_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram699_run32.bind (run row27686Orientation.signs 24 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130))).map Grid.toRows)
private def box27686_1_gram699_run64 : Option (Grid 12) := box27686_1_gram699_run64Rows.map Grid.ofRows
private theorem box27686_1_gram699_run64_eq : (box27686_1_gram699_run32.bind (run row27686Orientation.signs 24 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130)) = box27686_1_gram699_run64 := by decide +kernel

private theorem box27686_1_gram699_run : box27686_1_gram693_right.bind (run row27686Orientation.signs 88 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130321084a721a761a5647587a382a380a3a27380a2a382a372a671647182616451a0318621762160212130321021a76175a2738273a37276212130321021a761a587a3a27376a2a3726372a6212130321021a761a5a273a372a6212130321021a7a273a372537140312130321043a782a721a761a5a27387a175a154a1a471a371) = box27686_1_gram699_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130321084a721a761a5647587a382a380a3a27380a2a382a372a671647182616451a0318621762160212130321021a76175a2738273a37276212130321021a761a587a3a27376a2a3726372a6212130321021a761a5a273a372a6212130321021a7a273a372537140312130321043a782a721a761a5a27387a175a154a1a471a371 box27686_1_gram699_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130321084a721a761a5647587a382a380a3a27380a2a382a372a671647182616451a0318621762160212130321021a76175a2738273a37276212130321021a761a5 box27686_1_gram699_run32_eq (box27686_1_gram699_run64_eq))

def box27686_1_gram699 : Tree 12 := .close 88 0x8162813261328261321086b963b996b8b39821a798b6617575a382a3a273a382a3726371826186217621984096402130321084a721a761a5647587a382a380a3a27380a2a382a372a671647182616451a0318621762160212130321021a76175a2738273a37276212130321021a761a587a3a27376a2a3726372a6212130321021a761a5a273a372a6212130321021a7a273a372537140312130321043a782a721a761a5a27387a175a154a1a471a371
private theorem box27686_1_gram699_checked : box27686_1_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram693_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram699_run (by decide +kernel)

def box27686_1_gram693 : Tree 12 := .split 13 0x213032102130321021303210217332102173a072547143717031 1 10 (132902723294452) box27686_1_gram694 box27686_1_gram699
theorem box27686_1_gram693_checked : box27686_1_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram675_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram693_run box27686_1_gram693_left_eq box27686_1_gram693_right_eq box27686_1_gram694_checked box27686_1_gram699_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
