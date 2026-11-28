module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram671_right.bind (run row27686Orientation.signs 17 0xa37221303210a27321303210954121303210217332102173a0725471a37143717031))).map Grid.toRows)
private def box27686_0_gram689_run0 : Option (Grid 12) := box27686_0_gram689_run0Rows.map Grid.ofRows
private theorem box27686_0_gram689_run0_eq : (box27686_0_gram671_right.bind (run row27686Orientation.signs 17 0xa37221303210a27321303210954121303210217332102173a0725471a37143717031)) = box27686_0_gram689_run0 := by decide +kernel

private theorem box27686_0_gram689_run : box27686_0_gram671_right.bind (run row27686Orientation.signs 17 0xa37221303210a27321303210954121303210217332102173a0725471a37143717031) = box27686_0_gram689_run0 :=
  box27686_0_gram689_run0_eq

private def box27686_0_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram689_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram689_left : Option (Grid 12) := box27686_0_gram689_leftRows.map Grid.ofRows
private theorem box27686_0_gram689_left_eq : splitChild? row27686Orientation.signs box27686_0_gram689_run0 0 0 1 10 (132586579960203) false = box27686_0_gram689_left := by decide +kernel

private def box27686_0_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram689_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram689_right : Option (Grid 12) := box27686_0_gram689_rightRows.map Grid.ofRows
private theorem box27686_0_gram689_right_eq : splitChild? row27686Orientation.signs box27686_0_gram689_run0 0 0 1 10 (132586579960203) true = box27686_0_gram689_right := by decide +kernel

private def box27686_0_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram689_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_0_gram690_run0 : Option (Grid 12) := box27686_0_gram690_run0Rows.map Grid.ofRows
private theorem box27686_0_gram690_run0_eq : (box27686_0_gram689_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_0_gram690_run0 := by decide +kernel

private theorem box27686_0_gram690_run : box27686_0_gram689_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_0_gram690_run0 :=
  box27686_0_gram690_run0_eq

private def box27686_0_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram690_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram690_left : Option (Grid 12) := box27686_0_gram690_leftRows.map Grid.ofRows
private theorem box27686_0_gram690_left_eq : splitChild? row27686Orientation.signs box27686_0_gram690_run0 0 0 3 7 (70248578464206) false = box27686_0_gram690_left := by decide +kernel

private def box27686_0_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram690_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram690_right : Option (Grid 12) := box27686_0_gram690_rightRows.map Grid.ofRows
private theorem box27686_0_gram690_right_eq : splitChild? row27686Orientation.signs box27686_0_gram690_run0 0 0 3 7 (70248578464206) true = box27686_0_gram690_right := by decide +kernel

private def box27686_0_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram690_left.bind (run row27686Orientation.signs 32 0x409884a798b69683873296718671637182614031984063a884a743a798b686a5a675617587a385a375a380a38173a073a382a372a0728732a67196718261321061a58573a27382739753a6718671762195402130321061757621974091402130321061a55073a65376536352703287a1503140312130321043a787a3527321736372a37153717031))).map Grid.toRows)
private def box27686_0_gram691_run0 : Option (Grid 12) := box27686_0_gram691_run0Rows.map Grid.ofRows
private theorem box27686_0_gram691_run0_eq : (box27686_0_gram690_left.bind (run row27686Orientation.signs 32 0x409884a798b69683873296718671637182614031984063a884a743a798b686a5a675617587a385a375a380a38173a073a382a372a0728732a67196718261321061a58573a27382739753a6718671762195402130321061757621974091402130321061a55073a65376536352703287a1503140312130321043a787a3527321736372a37153717031)) = box27686_0_gram691_run0 := by decide +kernel

private def box27686_0_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram691_run0.bind (run row27686Orientation.signs 32 0x409884a798b69683873296718671637182614031984063a884a743a798b686a5a675617587a385a375a380a38173a073a382a372a0728732a67196718261321061a58573a2738273))).map Grid.toRows)
private def box27686_0_gram691_run32 : Option (Grid 12) := box27686_0_gram691_run32Rows.map Grid.ofRows
private theorem box27686_0_gram691_run32_eq : (box27686_0_gram691_run0.bind (run row27686Orientation.signs 32 0x409884a798b69683873296718671637182614031984063a884a743a798b686a5a675617587a385a375a380a38173a073a382a372a0728732a67196718261321061a58573a2738273)) = box27686_0_gram691_run32 := by decide +kernel

private def box27686_0_gram691_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram691_run32.bind (run row27686Orientation.signs 4 0x409884a798b69683))).map Grid.toRows)
private def box27686_0_gram691_run64 : Option (Grid 12) := box27686_0_gram691_run64Rows.map Grid.ofRows
private theorem box27686_0_gram691_run64_eq : (box27686_0_gram691_run32.bind (run row27686Orientation.signs 4 0x409884a798b69683)) = box27686_0_gram691_run64 := by decide +kernel

private theorem box27686_0_gram691_run : box27686_0_gram690_left.bind (run row27686Orientation.signs 68 0x409884a798b69683873296718671637182614031984063a884a743a798b686a5a675617587a385a375a380a38173a073a382a372a0728732a67196718261321061a58573a27382739753a6718671762195402130321061757621974091402130321061a55073a65376536352703287a1503140312130321043a787a3527321736372a37153717031) = box27686_0_gram691_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x409884a798b69683873296718671637182614031984063a884a743a798b686a5a675617587a385a375a380a38173a073a382a372a0728732a67196718261321061a58573a27382739753a6718671762195402130321061757621974091402130321061a55073a65376536352703287a1503140312130321043a787a3527321736372a37153717031 box27686_0_gram691_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x409884a798b69683873296718671637182614031984063a884a743a798b686a5a675617587a385a375a380a38173a073a382a372a0728732a67196718261321061a58573a2738273 box27686_0_gram691_run32_eq (box27686_0_gram691_run64_eq))

def box27686_0_gram691 : Tree 12 := .close 68 0x409884a798b69683873296718671637182614031984063a884a743a798b686a5a675617587a385a375a380a38173a073a382a372a0728732a67196718261321061a58573a27382739753a6718671762195402130321061757621974091402130321061a55073a65376536352703287a1503140312130321043a787a3527321736372a37153717031
private theorem box27686_0_gram691_checked : box27686_0_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram690_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram691_run (by decide +kernel)

private def box27686_0_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram690_right.bind (run row27686Orientation.signs 8 0x213032102130321043a787a32173a371))).map Grid.toRows)
private def box27686_0_gram692_run0 : Option (Grid 12) := box27686_0_gram692_run0Rows.map Grid.ofRows
private theorem box27686_0_gram692_run0_eq : (box27686_0_gram690_right.bind (run row27686Orientation.signs 8 0x213032102130321043a787a32173a371)) = box27686_0_gram692_run0 := by decide +kernel

private theorem box27686_0_gram692_run : box27686_0_gram690_right.bind (run row27686Orientation.signs 8 0x213032102130321043a787a32173a371) = box27686_0_gram692_run0 :=
  box27686_0_gram692_run0_eq

private def box27686_0_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram692_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram692_left : Option (Grid 12) := box27686_0_gram692_leftRows.map Grid.ofRows
private theorem box27686_0_gram692_left_eq : splitChild? row27686Orientation.signs box27686_0_gram692_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram692_left := by decide +kernel

private def box27686_0_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram692_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram692_right : Option (Grid 12) := box27686_0_gram692_rightRows.map Grid.ofRows
private theorem box27686_0_gram692_right_eq : splitChild? row27686Orientation.signs box27686_0_gram692_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram692_right := by decide +kernel

private def box27686_0_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram692_left.bind (run row27686Orientation.signs 31 0x86b996b898b6967186717621984061a5a62184a061a58073a6537653635297314031632084a787a3a2735273a0739143607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_0_gram693_run0 : Option (Grid 12) := box27686_0_gram693_run0Rows.map Grid.ofRows
private theorem box27686_0_gram693_run0_eq : (box27686_0_gram692_left.bind (run row27686Orientation.signs 31 0x86b996b898b6967186717621984061a5a62184a061a58073a6537653635297314031632084a787a3a2735273a0739143607275a1a471a371537143717031)) = box27686_0_gram693_run0 := by decide +kernel

private theorem box27686_0_gram693_run : box27686_0_gram692_left.bind (run row27686Orientation.signs 31 0x86b996b898b6967186717621984061a5a62184a061a58073a6537653635297314031632084a787a3a2735273a0739143607275a1a471a371537143717031) = box27686_0_gram693_run0 :=
  box27686_0_gram693_run0_eq

def box27686_0_gram693 : Tree 12 := .close 31 0x86b996b898b6967186717621984061a5a62184a061a58073a6537653635297314031632084a787a3a2735273a0739143607275a1a471a371537143717031
private theorem box27686_0_gram693_checked : box27686_0_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram693_run (by decide +kernel)

private def box27686_0_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram692_right.bind (run row27686Orientation.signs 32 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451762198402130321096b863a884a742a7a685617587a38573a27382734273817380739753a37287a1a6718671647185417621a94098402130321084a761a5a97487a3a2738173a0738073a6537653a372a072635287a184715371403121306320321043a787a3a273527381732173607287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_0_gram694_run0 : Option (Grid 12) := box27686_0_gram694_run0Rows.map Grid.ofRows
private theorem box27686_0_gram694_run0_eq : (box27686_0_gram692_right.bind (run row27686Orientation.signs 32 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451762198402130321096b863a884a742a7a685617587a38573a27382734273817380739753a37287a1a6718671647185417621a94098402130321084a761a5a97487a3a2738173a0738073a6537653a372a072635287a184715371403121306320321043a787a3a273527381732173607287a175a1a4715471a371537143717031)) = box27686_0_gram694_run0 := by decide +kernel

private def box27686_0_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram694_run0.bind (run row27686Orientation.signs 32 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451762198402130321096b863a884a742a7a685617587a38573a27382734273817380739753a37287a1a6718671647185417621a94098402130321084a761a5a974))).map Grid.toRows)
private def box27686_0_gram694_run32 : Option (Grid 12) := box27686_0_gram694_run32Rows.map Grid.ofRows
private theorem box27686_0_gram694_run32_eq : (box27686_0_gram694_run0.bind (run row27686Orientation.signs 32 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451762198402130321096b863a884a742a7a685617587a38573a27382734273817380739753a37287a1a6718671647185417621a94098402130321084a761a5a974)) = box27686_0_gram694_run32 := by decide +kernel

private def box27686_0_gram694_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram694_run32.bind (run row27686Orientation.signs 21 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451))).map Grid.toRows)
private def box27686_0_gram694_run64 : Option (Grid 12) := box27686_0_gram694_run64Rows.map Grid.ofRows
private theorem box27686_0_gram694_run64_eq : (box27686_0_gram694_run32.bind (run row27686Orientation.signs 21 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451)) = box27686_0_gram694_run64 := by decide +kernel

private theorem box27686_0_gram694_run : box27686_0_gram692_right.bind (run row27686Orientation.signs 85 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451762198402130321096b863a884a742a7a685617587a38573a27382734273817380739753a37287a1a6718671647185417621a94098402130321084a761a5a97487a3a2738173a0738073a6537653a372a072635287a184715371403121306320321043a787a3a273527381732173607287a175a1a4715471a371537143717031) = box27686_0_gram694_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451762198402130321096b863a884a742a7a685617587a38573a27382734273817380739753a37287a1a6718671647185417621a94098402130321084a761a5a97487a3a2738173a0738073a6537653a372a072635287a184715371403121306320321043a787a3a273527381732173607287a175a1a4715471a371537143717031 box27686_0_gram694_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451762198402130321096b863a884a742a7a685617587a38573a27382734273817380739753a37287a1a6718671647185417621a94098402130321084a761a5a974 box27686_0_gram694_run32_eq (box27686_0_gram694_run64_eq))

def box27686_0_gram694 : Tree 12 := .close 85 0x906464a390a3a6936493a6839683a07343a2a382a372607264a1a6817681a67196718671637182616451762198402130321096b863a884a742a7a685617587a38573a27382734273817380739753a37287a1a6718671647185417621a94098402130321084a761a5a97487a3a2738173a0738073a6537653a372a072635287a184715371403121306320321043a787a3a273527381732173607287a175a1a4715471a371537143717031
private theorem box27686_0_gram694_checked : box27686_0_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram694_run (by decide +kernel)

def box27686_0_gram692 : Tree 12 := .split 8 0x213032102130321043a787a32173a371 1 7 (-25507548262540) box27686_0_gram693 box27686_0_gram694
private theorem box27686_0_gram692_checked : box27686_0_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram692_run box27686_0_gram692_left_eq box27686_0_gram692_right_eq box27686_0_gram693_checked box27686_0_gram694_checked

def box27686_0_gram690 : Tree 12 := .split 3 0x75a154a1a471 3 7 (70248578464206) box27686_0_gram691 box27686_0_gram692
private theorem box27686_0_gram690_checked : box27686_0_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram689_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram690_run box27686_0_gram690_left_eq box27686_0_gram690_right_eq box27686_0_gram691_checked box27686_0_gram692_checked

private def box27686_0_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram689_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6617575a3a382a3728261862176216021984096402130321084a721a761a5647587a382a380a3a273a382a672a372647182616451a0318621762160212130321021a761a5a2738273a372a62121306320321021a761a587a3a273a372a6212130321021a761a5a273a372537140312130321043a782a721a7a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_0_gram695_run0 : Option (Grid 12) := box27686_0_gram695_run0Rows.map Grid.ofRows
private theorem box27686_0_gram695_run0_eq : (box27686_0_gram689_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6617575a3a382a3728261862176216021984096402130321084a721a761a5647587a382a380a3a273a382a672a372647182616451a0318621762160212130321021a761a5a2738273a372a62121306320321021a761a587a3a273a372a6212130321021a761a5a273a372537140312130321043a782a721a7a27387a175a154a1a471a371)) = box27686_0_gram695_run0 := by decide +kernel

private def box27686_0_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram695_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6617575a3a382a3728261862176216021984096402130321084a721a761a5647587a382a380a3a273a382a672a372647182616451a0318621762160212130321021a761a5))).map Grid.toRows)
private def box27686_0_gram695_run32 : Option (Grid 12) := box27686_0_gram695_run32Rows.map Grid.ofRows
private theorem box27686_0_gram695_run32_eq : (box27686_0_gram695_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6617575a3a382a3728261862176216021984096402130321084a721a761a5647587a382a380a3a273a382a672a372647182616451a0318621762160212130321021a761a5)) = box27686_0_gram695_run32 := by decide +kernel

private def box27686_0_gram695_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram695_run32.bind (run row27686Orientation.signs 9 0x6431649063b996b8b39843a798b6617575a3))).map Grid.toRows)
private def box27686_0_gram695_run64 : Option (Grid 12) := box27686_0_gram695_run64Rows.map Grid.ofRows
private theorem box27686_0_gram695_run64_eq : (box27686_0_gram695_run32.bind (run row27686Orientation.signs 9 0x6431649063b996b8b39843a798b6617575a3)) = box27686_0_gram695_run64 := by decide +kernel

private theorem box27686_0_gram695_run : box27686_0_gram689_right.bind (run row27686Orientation.signs 73 0x6431649063b996b8b39843a798b6617575a3a382a3728261862176216021984096402130321084a721a761a5647587a382a380a3a273a382a672a372647182616451a0318621762160212130321021a761a5a2738273a372a62121306320321021a761a587a3a273a372a6212130321021a761a5a273a372537140312130321043a782a721a7a27387a175a154a1a471a371) = box27686_0_gram695_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x6431649063b996b8b39843a798b6617575a3a382a3728261862176216021984096402130321084a721a761a5647587a382a380a3a273a382a672a372647182616451a0318621762160212130321021a761a5a2738273a372a62121306320321021a761a587a3a273a372a6212130321021a761a5a273a372537140312130321043a782a721a7a27387a175a154a1a471a371 box27686_0_gram695_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x6431649063b996b8b39843a798b6617575a3a382a3728261862176216021984096402130321084a721a761a5647587a382a380a3a273a382a672a372647182616451a0318621762160212130321021a761a5 box27686_0_gram695_run32_eq (box27686_0_gram695_run64_eq))

def box27686_0_gram695 : Tree 12 := .close 73 0x6431649063b996b8b39843a798b6617575a3a382a3728261862176216021984096402130321084a721a761a5647587a382a380a3a273a382a672a372647182616451a0318621762160212130321021a761a5a2738273a372a62121306320321021a761a587a3a273a372a6212130321021a761a5a273a372537140312130321043a782a721a7a27387a175a154a1a471a371
private theorem box27686_0_gram695_checked : box27686_0_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram695_run (by decide +kernel)

def box27686_0_gram689 : Tree 12 := .split 17 0xa37221303210a27321303210954121303210217332102173a0725471a37143717031 1 10 (132586579960203) box27686_0_gram690 box27686_0_gram695
theorem box27686_0_gram689_checked : box27686_0_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram689_run box27686_0_gram689_left_eq box27686_0_gram689_right_eq box27686_0_gram690_checked box27686_0_gram695_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
