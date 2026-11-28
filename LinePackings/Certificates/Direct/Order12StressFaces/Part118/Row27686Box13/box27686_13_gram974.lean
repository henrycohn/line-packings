module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram954_right.bind (run row27686Orientation.signs 32 0x762121303210617575a321737132703253717621213032102173213032102173615271322130321075a352732173765353712130321075a321736372537195412130321075a321735471a37121303210))).map Grid.toRows)
private def box27686_13_gram974_run0 : Option (Grid 12) := box27686_13_gram974_run0Rows.map Grid.ofRows
private theorem box27686_13_gram974_run0_eq : (box27686_13_gram954_right.bind (run row27686Orientation.signs 32 0x762121303210617575a321737132703253717621213032102173213032102173615271322130321075a352732173765353712130321075a321736372537195412130321075a321735471a37121303210)) = box27686_13_gram974_run0 := by decide +kernel

private def box27686_13_gram974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram974_run0.bind (run row27686Orientation.signs 8 0x762121303210617575a3217371327032))).map Grid.toRows)
private def box27686_13_gram974_run32 : Option (Grid 12) := box27686_13_gram974_run32Rows.map Grid.ofRows
private theorem box27686_13_gram974_run32_eq : (box27686_13_gram974_run0.bind (run row27686Orientation.signs 8 0x762121303210617575a3217371327032)) = box27686_13_gram974_run32 := by decide +kernel

private theorem box27686_13_gram974_run : box27686_13_gram954_right.bind (run row27686Orientation.signs 40 0x762121303210617575a321737132703253717621213032102173213032102173615271322130321075a352732173765353712130321075a321736372537195412130321075a321735471a37121303210) = box27686_13_gram974_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x762121303210617575a321737132703253717621213032102173213032102173615271322130321075a352732173765353712130321075a321736372537195412130321075a321735471a37121303210 box27686_13_gram974_run0_eq (box27686_13_gram974_run32_eq)

private def box27686_13_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram974_run32 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram974_left : Option (Grid 12) := box27686_13_gram974_leftRows.map Grid.ofRows
private theorem box27686_13_gram974_left_eq : splitChild? row27686Orientation.signs box27686_13_gram974_run32 0 0 1 10 (136710626180799) false = box27686_13_gram974_left := by decide +kernel

private def box27686_13_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram974_run32 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram974_right : Option (Grid 12) := box27686_13_gram974_rightRows.map Grid.ofRows
private theorem box27686_13_gram974_right_eq : splitChild? row27686Orientation.signs box27686_13_gram974_run32 0 0 1 10 (136710626180799) true = box27686_13_gram974_right := by decide +kernel

private def box27686_13_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram974_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_13_gram975_run0 : Option (Grid 12) := box27686_13_gram975_run0Rows.map Grid.ofRows
private theorem box27686_13_gram975_run0_eq : (box27686_13_gram974_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_13_gram975_run0 := by decide +kernel

private theorem box27686_13_gram975_run : box27686_13_gram974_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_13_gram975_run0 :=
  box27686_13_gram975_run0_eq

private def box27686_13_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram975_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram975_left : Option (Grid 12) := box27686_13_gram975_leftRows.map Grid.ofRows
private theorem box27686_13_gram975_left_eq : splitChild? row27686Orientation.signs box27686_13_gram975_run0 0 0 3 7 (26675891256843) false = box27686_13_gram975_left := by decide +kernel

private def box27686_13_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram975_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram975_right : Option (Grid 12) := box27686_13_gram975_rightRows.map Grid.ofRows
private theorem box27686_13_gram975_right_eq : splitChild? row27686Orientation.signs box27686_13_gram975_run0 0 0 3 7 (26675891256843) true = box27686_13_gram975_right := by decide +kernel

private def box27686_13_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram975_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375967475a3649398539543a38296718671857164715471637153714371827182619731762173219140213032106175957487a375a391436432713286715471a37153714371827142719731423140317621a32163212130321043a7617587a375a3a27321737132a371))).map Grid.toRows)
private def box27686_13_gram976_run0 : Option (Grid 12) := box27686_13_gram976_run0Rows.map Grid.ofRows
private theorem box27686_13_gram976_run0_eq : (box27686_13_gram975_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375967475a3649398539543a38296718671857164715471637153714371827182619731762173219140213032106175957487a375a391436432713286715471a37153714371827142719731423140317621a32163212130321043a7617587a375a3a27321737132a371)) = box27686_13_gram976_run0 := by decide +kernel

private def box27686_13_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram976_run0.bind (run row27686Orientation.signs 24 0x63b8b39898b66375967475a3649398539543a38296718671857164715471637153714371827182619731762173219140))).map Grid.toRows)
private def box27686_13_gram976_run32 : Option (Grid 12) := box27686_13_gram976_run32Rows.map Grid.ofRows
private theorem box27686_13_gram976_run32_eq : (box27686_13_gram976_run0.bind (run row27686Orientation.signs 24 0x63b8b39898b66375967475a3649398539543a38296718671857164715471637153714371827182619731762173219140)) = box27686_13_gram976_run32 := by decide +kernel

private theorem box27686_13_gram976_run : box27686_13_gram975_left.bind (run row27686Orientation.signs 56 0x63b8b39898b66375967475a3649398539543a38296718671857164715471637153714371827182619731762173219140213032106175957487a375a391436432713286715471a37153714371827142719731423140317621a32163212130321043a7617587a375a3a27321737132a371) = box27686_13_gram976_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b8b39898b66375967475a3649398539543a38296718671857164715471637153714371827182619731762173219140213032106175957487a375a391436432713286715471a37153714371827142719731423140317621a32163212130321043a7617587a375a3a27321737132a371 box27686_13_gram976_run0_eq (box27686_13_gram976_run32_eq)

def box27686_13_gram976 : Tree 12 := .close 56 0x63b8b39898b66375967475a3649398539543a38296718671857164715471637153714371827182619731762173219140213032106175957487a375a391436432713286715471a37153714371827142719731423140317621a32163212130321043a7617587a375a3a27321737132a371
private theorem box27686_13_gram976_checked : box27686_13_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram975_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram976_run (by decide +kernel)

private def box27686_13_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram975_right.bind (run row27686Orientation.signs 32 0x43a761a5a273a3828261a621a32161a5a273a3828261a621a32161a5a2738273a3828261a621a32161a587a3a2738273a382713282617031a621a3212130321061a587a3a2738273a3828261a621a3212130321061a587a3a273827321738671a621a3212130321061a587a3a273a621a321a2732173))).map Grid.toRows)
private def box27686_13_gram977_run0 : Option (Grid 12) := box27686_13_gram977_run0Rows.map Grid.ofRows
private theorem box27686_13_gram977_run0_eq : (box27686_13_gram975_right.bind (run row27686Orientation.signs 32 0x43a761a5a273a3828261a621a32161a5a273a3828261a621a32161a5a2738273a3828261a621a32161a587a3a2738273a382713282617031a621a3212130321061a587a3a2738273a3828261a621a3212130321061a587a3a273827321738671a621a3212130321061a587a3a273a621a321a2732173)) = box27686_13_gram977_run0 := by decide +kernel

private def box27686_13_gram977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram977_run0.bind (run row27686Orientation.signs 27 0x43a761a5a273a3828261a621a32161a5a273a3828261a621a32161a5a2738273a3828261a621a32161a587a3a2738273a38271328261))).map Grid.toRows)
private def box27686_13_gram977_run32 : Option (Grid 12) := box27686_13_gram977_run32Rows.map Grid.ofRows
private theorem box27686_13_gram977_run32_eq : (box27686_13_gram977_run0.bind (run row27686Orientation.signs 27 0x43a761a5a273a3828261a621a32161a5a273a3828261a621a32161a5a2738273a3828261a621a32161a587a3a2738273a38271328261)) = box27686_13_gram977_run32 := by decide +kernel

private theorem box27686_13_gram977_run : box27686_13_gram975_right.bind (run row27686Orientation.signs 59 0x43a761a5a273a3828261a621a32161a5a273a3828261a621a32161a5a2738273a3828261a621a32161a587a3a2738273a382713282617031a621a3212130321061a587a3a2738273a3828261a621a3212130321061a587a3a273827321738671a621a3212130321061a587a3a273a621a321a2732173) = box27686_13_gram977_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x43a761a5a273a3828261a621a32161a5a273a3828261a621a32161a5a2738273a3828261a621a32161a587a3a2738273a382713282617031a621a3212130321061a587a3a2738273a3828261a621a3212130321061a587a3a273827321738671a621a3212130321061a587a3a273a621a321a2732173 box27686_13_gram977_run0_eq (box27686_13_gram977_run32_eq)

private def box27686_13_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram977_run32 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram977_left : Option (Grid 12) := box27686_13_gram977_leftRows.map Grid.ofRows
private theorem box27686_13_gram977_left_eq : splitChild? row27686Orientation.signs box27686_13_gram977_run32 0 0 1 10 (125100074796425) false = box27686_13_gram977_left := by decide +kernel

private def box27686_13_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram977_run32 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram977_right : Option (Grid 12) := box27686_13_gram977_rightRows.map Grid.ofRows
private theorem box27686_13_gram977_right_eq : splitChild? row27686Orientation.signs box27686_13_gram977_run32 0 0 1 10 (125100074796425) true = box27686_13_gram977_right := by decide +kernel

private def box27686_13_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram977_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b6637186219840964084a761a587a382a380a3a2738173a0738073a3826072873287a164a182a1647182614031a6217621a3216021))).map Grid.toRows)
private def box27686_13_gram978_run0 : Option (Grid 12) := box27686_13_gram978_run0Rows.map Grid.ofRows
private theorem box27686_13_gram978_run0_eq : (box27686_13_gram977_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b6637186219840964084a761a587a382a380a3a2738173a0738073a3826072873287a164a182a1647182614031a6217621a3216021)) = box27686_13_gram978_run0 := by decide +kernel

private theorem box27686_13_gram978_run : box27686_13_gram977_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b6637186219840964084a761a587a382a380a3a2738173a0738073a3826072873287a164a182a1647182614031a6217621a3216021) = box27686_13_gram978_run0 :=
  box27686_13_gram978_run0_eq

def box27686_13_gram978 : Tree 12 := .close 30 0x63b996b8b39898b6637186219840964084a761a587a382a380a3a2738173a0738073a3826072873287a164a182a1647182614031a6217621a3216021
private theorem box27686_13_gram978_checked : box27686_13_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram977_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram978_run (by decide +kernel)

private def box27686_13_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram977_right.bind (run row27686Orientation.signs 32 0x63b8b3a6637575a3a653a382a632763263b9b39898b68671637153718261964061a5647587a34031a6217621a32160216490964043a761a56475a27375a164a154a16471a3714031a6216021))).map Grid.toRows)
private def box27686_13_gram979_run0 : Option (Grid 12) := box27686_13_gram979_run0Rows.map Grid.ofRows
private theorem box27686_13_gram979_run0_eq : (box27686_13_gram977_right.bind (run row27686Orientation.signs 32 0x63b8b3a6637575a3a653a382a632763263b9b39898b68671637153718261964061a5647587a34031a6217621a32160216490964043a761a56475a27375a164a154a16471a3714031a6216021)) = box27686_13_gram979_run0 := by decide +kernel

private def box27686_13_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram979_run0.bind (run row27686Orientation.signs 6 0x63b8b3a6637575a3a653a382))).map Grid.toRows)
private def box27686_13_gram979_run32 : Option (Grid 12) := box27686_13_gram979_run32Rows.map Grid.ofRows
private theorem box27686_13_gram979_run32_eq : (box27686_13_gram979_run0.bind (run row27686Orientation.signs 6 0x63b8b3a6637575a3a653a382)) = box27686_13_gram979_run32 := by decide +kernel

private theorem box27686_13_gram979_run : box27686_13_gram977_right.bind (run row27686Orientation.signs 38 0x63b8b3a6637575a3a653a382a632763263b9b39898b68671637153718261964061a5647587a34031a6217621a32160216490964043a761a56475a27375a164a154a16471a3714031a6216021) = box27686_13_gram979_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b8b3a6637575a3a653a382a632763263b9b39898b68671637153718261964061a5647587a34031a6217621a32160216490964043a761a56475a27375a164a154a16471a3714031a6216021 box27686_13_gram979_run0_eq (box27686_13_gram979_run32_eq)

def box27686_13_gram979 : Tree 12 := .close 38 0x63b8b3a6637575a3a653a382a632763263b9b39898b68671637153718261964061a5647587a34031a6217621a32160216490964043a761a56475a27375a164a154a16471a3714031a6216021
private theorem box27686_13_gram979_checked : box27686_13_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram977_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram979_run (by decide +kernel)

def box27686_13_gram977 : Tree 12 := .split 59 0x43a761a5a273a3828261a621a32161a5a273a3828261a621a32161a5a2738273a3828261a621a32161a587a3a2738273a382713282617031a621a3212130321061a587a3a2738273a3828261a621a3212130321061a587a3a273827321738671a621a3212130321061a587a3a273a621a321a2732173 1 10 (125100074796425) box27686_13_gram978 box27686_13_gram979
private theorem box27686_13_gram977_checked : box27686_13_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram975_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram977_run box27686_13_gram977_left_eq box27686_13_gram977_right_eq box27686_13_gram978_checked box27686_13_gram979_checked

def box27686_13_gram975 : Tree 12 := .split 1 0xa471 3 7 (26675891256843) box27686_13_gram976 box27686_13_gram977
private theorem box27686_13_gram975_checked : box27686_13_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram974_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram975_run box27686_13_gram975_left_eq box27686_13_gram975_right_eq box27686_13_gram976_checked box27686_13_gram977_checked

private def box27686_13_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram974_right.bind (run row27686Orientation.signs 32 0x63b9b3a66375a653a6327632537163b9b39898b6985386719640954064756375617575a360727632857153715031602150216490964064756375617575a35273607276326371537164514031602143a7617587a375a3a27387a154a1a4716471a371537163213210))).map Grid.toRows)
private def box27686_13_gram980_run0 : Option (Grid 12) := box27686_13_gram980_run0Rows.map Grid.ofRows
private theorem box27686_13_gram980_run0_eq : (box27686_13_gram974_right.bind (run row27686Orientation.signs 32 0x63b9b3a66375a653a6327632537163b9b39898b6985386719640954064756375617575a360727632857153715031602150216490964064756375617575a35273607276326371537164514031602143a7617587a375a3a27387a154a1a4716471a371537163213210)) = box27686_13_gram980_run0 := by decide +kernel

private def box27686_13_gram980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram980_run0.bind (run row27686Orientation.signs 20 0x63b9b3a66375a653a6327632537163b9b39898b6985386719640954064756375617575a360727632))).map Grid.toRows)
private def box27686_13_gram980_run32 : Option (Grid 12) := box27686_13_gram980_run32Rows.map Grid.ofRows
private theorem box27686_13_gram980_run32_eq : (box27686_13_gram980_run0.bind (run row27686Orientation.signs 20 0x63b9b3a66375a653a6327632537163b9b39898b6985386719640954064756375617575a360727632)) = box27686_13_gram980_run32 := by decide +kernel

private theorem box27686_13_gram980_run : box27686_13_gram974_right.bind (run row27686Orientation.signs 52 0x63b9b3a66375a653a6327632537163b9b39898b6985386719640954064756375617575a360727632857153715031602150216490964064756375617575a35273607276326371537164514031602143a7617587a375a3a27387a154a1a4716471a371537163213210) = box27686_13_gram980_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b9b3a66375a653a6327632537163b9b39898b6985386719640954064756375617575a360727632857153715031602150216490964064756375617575a35273607276326371537164514031602143a7617587a375a3a27387a154a1a4716471a371537163213210 box27686_13_gram980_run0_eq (box27686_13_gram980_run32_eq)

def box27686_13_gram980 : Tree 12 := .close 52 0x63b9b3a66375a653a6327632537163b9b39898b6985386719640954064756375617575a360727632857153715031602150216490964064756375617575a35273607276326371537164514031602143a7617587a375a3a27387a154a1a4716471a371537163213210
private theorem box27686_13_gram980_checked : box27686_13_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram974_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram980_run (by decide +kernel)

def box27686_13_gram974 : Tree 12 := .split 40 0x762121303210617575a321737132703253717621213032102173213032102173615271322130321075a352732173765353712130321075a321736372537195412130321075a321735471a37121303210 1 10 (136710626180799) box27686_13_gram975 box27686_13_gram980
theorem box27686_13_gram974_checked : box27686_13_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram954_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram974_run box27686_13_gram974_left_eq box27686_13_gram974_right_eq box27686_13_gram975_checked box27686_13_gram980_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
