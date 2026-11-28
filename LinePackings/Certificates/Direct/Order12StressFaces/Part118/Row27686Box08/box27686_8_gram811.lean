module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram789_right.bind (run row27686Orientation.signs 12 0x213032102173213032102173213032102173547197312130))).map Grid.toRows)
private def box27686_8_gram811_run0 : Option (Grid 12) := box27686_8_gram811_run0Rows.map Grid.ofRows
private theorem box27686_8_gram811_run0_eq : (box27686_8_gram789_right.bind (run row27686Orientation.signs 12 0x213032102173213032102173213032102173547197312130)) = box27686_8_gram811_run0 := by decide +kernel

private theorem box27686_8_gram811_run : box27686_8_gram789_right.bind (run row27686Orientation.signs 12 0x213032102173213032102173213032102173547197312130) = box27686_8_gram811_run0 :=
  box27686_8_gram811_run0_eq

private def box27686_8_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram811_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram811_left : Option (Grid 12) := box27686_8_gram811_leftRows.map Grid.ofRows
private theorem box27686_8_gram811_left_eq : splitChild? row27686Orientation.signs box27686_8_gram811_run0 0 0 1 10 (135120817922785) false = box27686_8_gram811_left := by decide +kernel

private def box27686_8_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram811_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram811_right : Option (Grid 12) := box27686_8_gram811_rightRows.map Grid.ofRows
private theorem box27686_8_gram811_right_eq : splitChild? row27686Orientation.signs box27686_8_gram811_run0 0 0 1 10 (135120817922785) true = box27686_8_gram811_right := by decide +kernel

private def box27686_8_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram811_left.bind (run row27686Orientation.signs 12 0x61a5a62161a5a6216152a273527387a175a1a471a3716320))).map Grid.toRows)
private def box27686_8_gram812_run0 : Option (Grid 12) := box27686_8_gram812_run0Rows.map Grid.ofRows
private theorem box27686_8_gram812_run0_eq : (box27686_8_gram811_left.bind (run row27686Orientation.signs 12 0x61a5a62161a5a6216152a273527387a175a1a471a3716320)) = box27686_8_gram812_run0 := by decide +kernel

private theorem box27686_8_gram812_run : box27686_8_gram811_left.bind (run row27686Orientation.signs 12 0x61a5a62161a5a6216152a273527387a175a1a471a3716320) = box27686_8_gram812_run0 :=
  box27686_8_gram812_run0_eq

private def box27686_8_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram812_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram812_left : Option (Grid 12) := box27686_8_gram812_leftRows.map Grid.ofRows
private theorem box27686_8_gram812_left_eq : splitChild? row27686Orientation.signs box27686_8_gram812_run0 0 0 3 7 (48810529857805) false = box27686_8_gram812_left := by decide +kernel

private def box27686_8_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram812_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram812_right : Option (Grid 12) := box27686_8_gram812_rightRows.map Grid.ofRows
private theorem box27686_8_gram812_right_eq : splitChild? row27686Orientation.signs box27686_8_gram812_run0 0 0 3 7 (48810529857805) true = box27686_8_gram812_right := by decide +kernel

private def box27686_8_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram812_left.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840964084a76375617587a375a380a3a273a0738073a38287326432703264715371826142314031a32160212130321043a76375617575a3a2738273a38282a1537182617621a3212130321061a587a375a3a273a3828261a6212130321061a5a27382738671a62176212130321061a5a97487a3a2732173a072a37153717031a621))).map Grid.toRows)
private def box27686_8_gram813_run0 : Option (Grid 12) := box27686_8_gram813_run0Rows.map Grid.ofRows
private theorem box27686_8_gram813_run0_eq : (box27686_8_gram812_left.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840964084a76375617587a375a380a3a273a0738073a38287326432703264715371826142314031a32160212130321043a76375617575a3a2738273a38282a1537182617621a3212130321061a587a375a3a273a3828261a6212130321061a5a27382738671a62176212130321061a5a97487a3a2732173a072a37153717031a621)) = box27686_8_gram813_run0 := by decide +kernel

private def box27686_8_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram813_run0.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840964084a76375617587a375a380a3a273a0738073a38287326432703264715371826142314031a32160212130321043a76375617575a3a2738273a38282a15371))).map Grid.toRows)
private def box27686_8_gram813_run32 : Option (Grid 12) := box27686_8_gram813_run32Rows.map Grid.ofRows
private theorem box27686_8_gram813_run32_eq : (box27686_8_gram813_run0.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840964084a76375617587a375a380a3a273a0738073a38287326432703264715371826142314031a32160212130321043a76375617575a3a2738273a38282a15371)) = box27686_8_gram813_run32 := by decide +kernel

private def box27686_8_gram813_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram813_run32.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840))).map Grid.toRows)
private def box27686_8_gram813_run64 : Option (Grid 12) := box27686_8_gram813_run64Rows.map Grid.ofRows
private theorem box27686_8_gram813_run64_eq : (box27686_8_gram813_run32.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840)) = box27686_8_gram813_run64 := by decide +kernel

private theorem box27686_8_gram813_run : box27686_8_gram812_left.bind (run row27686Orientation.signs 96 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840964084a76375617587a375a380a3a273a0738073a38287326432703264715371826142314031a32160212130321043a76375617575a3a2738273a38282a1537182617621a3212130321061a587a375a3a273a3828261a6212130321061a5a27382738671a62176212130321061a5a97487a3a2732173a072a37153717031a621) = box27686_8_gram813_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840964084a76375617587a375a380a3a273a0738073a38287326432703264715371826142314031a32160212130321043a76375617575a3a2738273a38282a1537182617621a3212130321061a587a375a3a273a3828261a6212130321061a5a27382738671a62176212130321061a5a97487a3a2732173a072a37153717031a621 box27686_8_gram813_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840964084a76375617587a375a380a3a273a0738073a38287326432703264715371826142314031a32160212130321043a76375617575a3a2738273a38282a15371 box27686_8_gram813_run32_eq (box27686_8_gram813_run64_eq))

def box27686_8_gram813 : Tree 12 := .close 96 0x63b8b3a6ba86a653a3828261a621862163b8b39898b686a5617596a375a382a38573a27382738173a382873285716371537182718261a6217621a321a9409840964084a76375617587a375a380a3a273a0738073a38287326432703264715371826142314031a32160212130321043a76375617575a3a2738273a38282a1537182617621a3212130321061a587a375a3a273a3828261a6212130321061a5a27382738671a62176212130321061a5a97487a3a2732173a072a37153717031a621
private theorem box27686_8_gram813_checked : box27686_8_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram812_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram813_run (by decide +kernel)

private def box27686_8_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram812_right.bind (run row27686Orientation.signs 6 0x2130321043a761a52173a621))).map Grid.toRows)
private def box27686_8_gram814_run0 : Option (Grid 12) := box27686_8_gram814_run0Rows.map Grid.ofRows
private theorem box27686_8_gram814_run0_eq : (box27686_8_gram812_right.bind (run row27686Orientation.signs 6 0x2130321043a761a52173a621)) = box27686_8_gram814_run0 := by decide +kernel

private theorem box27686_8_gram814_run : box27686_8_gram812_right.bind (run row27686Orientation.signs 6 0x2130321043a761a52173a621) = box27686_8_gram814_run0 :=
  box27686_8_gram814_run0_eq

private def box27686_8_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram814_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram814_left : Option (Grid 12) := box27686_8_gram814_leftRows.map Grid.ofRows
private theorem box27686_8_gram814_left_eq : splitChild? row27686Orientation.signs box27686_8_gram814_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram814_left := by decide +kernel

private def box27686_8_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram814_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram814_right : Option (Grid 12) := box27686_8_gram814_rightRows.map Grid.ofRows
private theorem box27686_8_gram814_right_eq : splitChild? row27686Orientation.signs box27686_8_gram814_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram814_right := by decide +kernel

private def box27686_8_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram814_left.bind (run row27686Orientation.signs 19 0x7032326163b996b8b39898b698719671867163719731617587a3914375a1a371437170317621))).map Grid.toRows)
private def box27686_8_gram815_run0 : Option (Grid 12) := box27686_8_gram815_run0Rows.map Grid.ofRows
private theorem box27686_8_gram815_run0_eq : (box27686_8_gram814_left.bind (run row27686Orientation.signs 19 0x7032326163b996b8b39898b698719671867163719731617587a3914375a1a371437170317621)) = box27686_8_gram815_run0 := by decide +kernel

private theorem box27686_8_gram815_run : box27686_8_gram814_left.bind (run row27686Orientation.signs 19 0x7032326163b996b8b39898b698719671867163719731617587a3914375a1a371437170317621) = box27686_8_gram815_run0 :=
  box27686_8_gram815_run0_eq

def box27686_8_gram815 : Tree 12 := .close 19 0x7032326163b996b8b39898b698719671867163719731617587a3914375a1a371437170317621
private theorem box27686_8_gram815_checked : box27686_8_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram814_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram815_run (by decide +kernel)

private def box27686_8_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram814_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a390a380a38573a073a653a382a3728732a6716371537182614031a940984096402130321063a884a743a7617587a375a382a380a3a2738173a073a382a372a07287327032a671867164715371827182614031a621762160212130321043a76175a97487a3a2738273217387a175a18671a371437170317621))).map Grid.toRows)
private def box27686_8_gram816_run0 : Option (Grid 12) := box27686_8_gram816_run0Rows.map Grid.ofRows
private theorem box27686_8_gram816_run0_eq : (box27686_8_gram814_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a390a380a38573a073a653a382a3728732a6716371537182614031a940984096402130321063a884a743a7617587a375a382a380a3a2738173a073a382a372a07287327032a671867164715371827182614031a621762160212130321043a76175a97487a3a2738273217387a175a18671a371437170317621)) = box27686_8_gram816_run0 := by decide +kernel

private def box27686_8_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram816_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a390a380a38573a073a653a382a3728732a6716371537182614031a940984096402130321063a884a743a7617587a375a382a380a3a2738173))).map Grid.toRows)
private def box27686_8_gram816_run32 : Option (Grid 12) := box27686_8_gram816_run32Rows.map Grid.ofRows
private theorem box27686_8_gram816_run32_eq : (box27686_8_gram816_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a390a380a38573a073a653a382a3728732a6716371537182614031a940984096402130321063a884a743a7617587a375a382a380a3a2738173)) = box27686_8_gram816_run32 := by decide +kernel

private def box27686_8_gram816_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram816_run32.bind (run row27686Orientation.signs 3 0x409884a798b6))).map Grid.toRows)
private def box27686_8_gram816_run64 : Option (Grid 12) := box27686_8_gram816_run64Rows.map Grid.ofRows
private theorem box27686_8_gram816_run64_eq : (box27686_8_gram816_run32.bind (run row27686Orientation.signs 3 0x409884a798b6)) = box27686_8_gram816_run64 := by decide +kernel

private theorem box27686_8_gram816_run : box27686_8_gram814_right.bind (run row27686Orientation.signs 67 0x409884a798b686a587a396a385a390a380a38573a073a653a382a3728732a6716371537182614031a940984096402130321063a884a743a7617587a375a382a380a3a2738173a073a382a372a07287327032a671867164715371827182614031a621762160212130321043a76175a97487a3a2738273217387a175a18671a371437170317621) = box27686_8_gram816_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x409884a798b686a587a396a385a390a380a38573a073a653a382a3728732a6716371537182614031a940984096402130321063a884a743a7617587a375a382a380a3a2738173a073a382a372a07287327032a671867164715371827182614031a621762160212130321043a76175a97487a3a2738273217387a175a18671a371437170317621 box27686_8_gram816_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x409884a798b686a587a396a385a390a380a38573a073a653a382a3728732a6716371537182614031a940984096402130321063a884a743a7617587a375a382a380a3a2738173 box27686_8_gram816_run32_eq (box27686_8_gram816_run64_eq))

def box27686_8_gram816 : Tree 12 := .close 67 0x409884a798b686a587a396a385a390a380a38573a073a653a382a3728732a6716371537182614031a940984096402130321063a884a743a7617587a375a382a380a3a2738173a073a382a372a07287327032a671867164715371827182614031a621762160212130321043a76175a97487a3a2738273217387a175a18671a371437170317621
private theorem box27686_8_gram816_checked : box27686_8_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram814_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram816_run (by decide +kernel)

def box27686_8_gram814 : Tree 12 := .split 6 0x2130321043a761a52173a621 1 7 (-29626527727398) box27686_8_gram815 box27686_8_gram816
private theorem box27686_8_gram814_checked : box27686_8_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram812_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram814_run box27686_8_gram814_left_eq box27686_8_gram814_right_eq box27686_8_gram815_checked box27686_8_gram816_checked

def box27686_8_gram812 : Tree 12 := .split 12 0x61a5a62161a5a6216152a273527387a175a1a471a3716320 3 7 (48810529857805) box27686_8_gram813 box27686_8_gram814
private theorem box27686_8_gram812_checked : box27686_8_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram811_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram812_run box27686_8_gram812_left_eq box27686_8_gram812_right_eq box27686_8_gram813_checked box27686_8_gram814_checked

private def box27686_8_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram811_right.bind (run row27686Orientation.signs 16 0x645161a575a3a621762161a576a25371a62161a5a27375a154a1a471a3716320))).map Grid.toRows)
private def box27686_8_gram817_run0 : Option (Grid 12) := box27686_8_gram817_run0Rows.map Grid.ofRows
private theorem box27686_8_gram817_run0_eq : (box27686_8_gram811_right.bind (run row27686Orientation.signs 16 0x645161a575a3a621762161a576a25371a62161a5a27375a154a1a471a3716320)) = box27686_8_gram817_run0 := by decide +kernel

private theorem box27686_8_gram817_run : box27686_8_gram811_right.bind (run row27686Orientation.signs 16 0x645161a575a3a621762161a576a25371a62161a5a27375a154a1a471a3716320) = box27686_8_gram817_run0 :=
  box27686_8_gram817_run0_eq

private def box27686_8_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram817_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram817_left : Option (Grid 12) := box27686_8_gram817_leftRows.map Grid.ofRows
private theorem box27686_8_gram817_left_eq : splitChild? row27686Orientation.signs box27686_8_gram817_run0 0 0 3 7 (48810529857805) false = box27686_8_gram817_left := by decide +kernel

private def box27686_8_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram817_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram817_right : Option (Grid 12) := box27686_8_gram817_rightRows.map Grid.ofRows
private theorem box27686_8_gram817_right_eq : splitChild? row27686Orientation.signs box27686_8_gram817_run0 0 0 3 7 (48810529857805) true = box27686_8_gram817_right := by decide +kernel

private def box27686_8_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram817_left.bind (run row27686Orientation.signs 32 0x7653536276325371321063b9b39898b6637575a35273a382a372867153718261762196402130321061a5647587a375a3a2738273a382a3728261a6218621762160216490964021303210617575a3a2738273647153714031762160212130321043a76475617587a375a32173a3715371))).map Grid.toRows)
private def box27686_8_gram818_run0 : Option (Grid 12) := box27686_8_gram818_run0Rows.map Grid.ofRows
private theorem box27686_8_gram818_run0_eq : (box27686_8_gram817_left.bind (run row27686Orientation.signs 32 0x7653536276325371321063b9b39898b6637575a35273a382a372867153718261762196402130321061a5647587a375a3a2738273a382a3728261a6218621762160216490964021303210617575a3a2738273647153714031762160212130321043a76475617587a375a32173a3715371)) = box27686_8_gram818_run0 := by decide +kernel

private def box27686_8_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram818_run0.bind (run row27686Orientation.signs 24 0x7653536276325371321063b9b39898b6637575a35273a382a372867153718261762196402130321061a5647587a375a3))).map Grid.toRows)
private def box27686_8_gram818_run32 : Option (Grid 12) := box27686_8_gram818_run32Rows.map Grid.ofRows
private theorem box27686_8_gram818_run32_eq : (box27686_8_gram818_run0.bind (run row27686Orientation.signs 24 0x7653536276325371321063b9b39898b6637575a35273a382a372867153718261762196402130321061a5647587a375a3)) = box27686_8_gram818_run32 := by decide +kernel

private theorem box27686_8_gram818_run : box27686_8_gram817_left.bind (run row27686Orientation.signs 56 0x7653536276325371321063b9b39898b6637575a35273a382a372867153718261762196402130321061a5647587a375a3a2738273a382a3728261a6218621762160216490964021303210617575a3a2738273647153714031762160212130321043a76475617587a375a32173a3715371) = box27686_8_gram818_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7653536276325371321063b9b39898b6637575a35273a382a372867153718261762196402130321061a5647587a375a3a2738273a382a3728261a6218621762160216490964021303210617575a3a2738273647153714031762160212130321043a76475617587a375a32173a3715371 box27686_8_gram818_run0_eq (box27686_8_gram818_run32_eq)

def box27686_8_gram818 : Tree 12 := .close 56 0x7653536276325371321063b9b39898b6637575a35273a382a372867153718261762196402130321061a5647587a375a3a2738273a382a3728261a6218621762160216490964021303210617575a3a2738273647153714031762160212130321043a76475617587a375a32173a3715371
private theorem box27686_8_gram818_checked : box27686_8_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram817_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram818_run (by decide +kernel)

private def box27686_8_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram817_right.bind (run row27686Orientation.signs 28 0x957487a375a3a372964091402130321061a5a273a372647153714031a62160212130321075a3a27397402130321043a72173a372a3717031))).map Grid.toRows)
private def box27686_8_gram819_run0 : Option (Grid 12) := box27686_8_gram819_run0Rows.map Grid.ofRows
private theorem box27686_8_gram819_run0_eq : (box27686_8_gram817_right.bind (run row27686Orientation.signs 28 0x957487a375a3a372964091402130321061a5a273a372647153714031a62160212130321075a3a27397402130321043a72173a372a3717031)) = box27686_8_gram819_run0 := by decide +kernel

private theorem box27686_8_gram819_run : box27686_8_gram817_right.bind (run row27686Orientation.signs 28 0x957487a375a3a372964091402130321061a5a273a372647153714031a62160212130321075a3a27397402130321043a72173a372a3717031) = box27686_8_gram819_run0 :=
  box27686_8_gram819_run0_eq

private def box27686_8_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram819_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram819_left : Option (Grid 12) := box27686_8_gram819_leftRows.map Grid.ofRows
private theorem box27686_8_gram819_left_eq : splitChild? row27686Orientation.signs box27686_8_gram819_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram819_left := by decide +kernel

private def box27686_8_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram819_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram819_right : Option (Grid 12) := box27686_8_gram819_rightRows.map Grid.ofRows
private theorem box27686_8_gram819_right_eq : splitChild? row27686Orientation.signs box27686_8_gram819_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram819_right := by decide +kernel

private def box27686_8_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram819_left.bind (run row27686Orientation.signs 32 0x21b6b1a6ba86b27686a561a521a5b7648593b4936493b193b783b283a6738573a2738273527361735263a6537653763253718261643163b9b39898b687a375a3827398539543a372b16296718671547163719741973132a0617587a375a38573a273a0739143a072a3715371437170317621))).map Grid.toRows)
private def box27686_8_gram820_run0 : Option (Grid 12) := box27686_8_gram820_run0Rows.map Grid.ofRows
private theorem box27686_8_gram820_run0_eq : (box27686_8_gram819_left.bind (run row27686Orientation.signs 32 0x21b6b1a6ba86b27686a561a521a5b7648593b4936493b193b783b283a6738573a2738273527361735263a6537653763253718261643163b9b39898b687a375a3827398539543a372b16296718671547163719741973132a0617587a375a38573a273a0739143a072a3715371437170317621)) = box27686_8_gram820_run0 := by decide +kernel

private def box27686_8_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram820_run0.bind (run row27686Orientation.signs 25 0x21b6b1a6ba86b27686a561a521a5b7648593b4936493b193b783b283a6738573a2738273527361735263a653765376325371))).map Grid.toRows)
private def box27686_8_gram820_run32 : Option (Grid 12) := box27686_8_gram820_run32Rows.map Grid.ofRows
private theorem box27686_8_gram820_run32_eq : (box27686_8_gram820_run0.bind (run row27686Orientation.signs 25 0x21b6b1a6ba86b27686a561a521a5b7648593b4936493b193b783b283a6738573a2738273527361735263a653765376325371)) = box27686_8_gram820_run32 := by decide +kernel

private theorem box27686_8_gram820_run : box27686_8_gram819_left.bind (run row27686Orientation.signs 57 0x21b6b1a6ba86b27686a561a521a5b7648593b4936493b193b783b283a6738573a2738273527361735263a6537653763253718261643163b9b39898b687a375a3827398539543a372b16296718671547163719741973132a0617587a375a38573a273a0739143a072a3715371437170317621) = box27686_8_gram820_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x21b6b1a6ba86b27686a561a521a5b7648593b4936493b193b783b283a6738573a2738273527361735263a6537653763253718261643163b9b39898b687a375a3827398539543a372b16296718671547163719741973132a0617587a375a38573a273a0739143a072a3715371437170317621 box27686_8_gram820_run0_eq (box27686_8_gram820_run32_eq)

def box27686_8_gram820 : Tree 12 := .close 57 0x21b6b1a6ba86b27686a561a521a5b7648593b4936493b193b783b283a6738573a2738273527361735263a6537653763253718261643163b9b39898b687a375a3827398539543a372b16296718671547163719741973132a0617587a375a38573a273a0739143a072a3715371437170317621
private theorem box27686_8_gram820_checked : box27686_8_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram819_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram820_run (by decide +kernel)

private def box27686_8_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram819_right.bind (run row27686Orientation.signs 32 0x81b6b17686756175b79487a385a375a3b193857397539143a382a372b1625371827182618541762182a021303210b39884a743a721a798b696756175957487a375a3a273a0738073985397539543a07287a1b78186718571a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_8_gram821_run0 : Option (Grid 12) := box27686_8_gram821_run0Rows.map Grid.ofRows
private theorem box27686_8_gram821_run0_eq : (box27686_8_gram819_right.bind (run row27686Orientation.signs 32 0x81b6b17686756175b79487a385a375a3b193857397539143a382a372b1625371827182618541762182a021303210b39884a743a721a798b696756175957487a375a3a273a0738073985397539543a07287a1b78186718571a4715471a3715371437197317621)) = box27686_8_gram821_run0 := by decide +kernel

private def box27686_8_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram821_run0.bind (run row27686Orientation.signs 19 0x81b6b17686756175b79487a385a375a3b193857397539143a382a372b1625371827182618541))).map Grid.toRows)
private def box27686_8_gram821_run32 : Option (Grid 12) := box27686_8_gram821_run32Rows.map Grid.ofRows
private theorem box27686_8_gram821_run32_eq : (box27686_8_gram821_run0.bind (run row27686Orientation.signs 19 0x81b6b17686756175b79487a385a375a3b193857397539143a382a372b1625371827182618541)) = box27686_8_gram821_run32 := by decide +kernel

private theorem box27686_8_gram821_run : box27686_8_gram819_right.bind (run row27686Orientation.signs 51 0x81b6b17686756175b79487a385a375a3b193857397539143a382a372b1625371827182618541762182a021303210b39884a743a721a798b696756175957487a375a3a273a0738073985397539543a07287a1b78186718571a4715471a3715371437197317621) = box27686_8_gram821_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81b6b17686756175b79487a385a375a3b193857397539143a382a372b1625371827182618541762182a021303210b39884a743a721a798b696756175957487a375a3a273a0738073985397539543a07287a1b78186718571a4715471a3715371437197317621 box27686_8_gram821_run0_eq (box27686_8_gram821_run32_eq)

def box27686_8_gram821 : Tree 12 := .close 51 0x81b6b17686756175b79487a385a375a3b193857397539143a382a372b1625371827182618541762182a021303210b39884a743a721a798b696756175957487a375a3a273a0738073985397539543a07287a1b78186718571a4715471a3715371437197317621
private theorem box27686_8_gram821_checked : box27686_8_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram819_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram821_run (by decide +kernel)

def box27686_8_gram819 : Tree 12 := .split 28 0x957487a375a3a372964091402130321061a5a273a372647153714031a62160212130321075a3a27397402130321043a72173a372a3717031 1 7 (-29626527727398) box27686_8_gram820 box27686_8_gram821
private theorem box27686_8_gram819_checked : box27686_8_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram817_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram819_run box27686_8_gram819_left_eq box27686_8_gram819_right_eq box27686_8_gram820_checked box27686_8_gram821_checked

def box27686_8_gram817 : Tree 12 := .split 16 0x645161a575a3a621762161a576a25371a62161a5a27375a154a1a471a3716320 3 7 (48810529857805) box27686_8_gram818 box27686_8_gram819
private theorem box27686_8_gram817_checked : box27686_8_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram811_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram817_run box27686_8_gram817_left_eq box27686_8_gram817_right_eq box27686_8_gram818_checked box27686_8_gram819_checked

def box27686_8_gram811 : Tree 12 := .split 12 0x213032102173213032102173213032102173547197312130 1 10 (135120817922785) box27686_8_gram812 box27686_8_gram817
theorem box27686_8_gram811_checked : box27686_8_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram789_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram811_run box27686_8_gram811_left_eq box27686_8_gram811_right_eq box27686_8_gram812_checked box27686_8_gram817_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
