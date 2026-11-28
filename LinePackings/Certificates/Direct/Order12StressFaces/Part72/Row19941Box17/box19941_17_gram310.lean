module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_17_gram310_run : box19941_17_gram274_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram274_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram274_right

private def box19941_17_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram274_right 0 0 3 11 (-80651802862803) false).map Grid.toRows)
private def box19941_17_gram310_left : Option (Grid 12) := box19941_17_gram310_leftRows.map Grid.ofRows
private theorem box19941_17_gram310_left_eq : splitChild? row19941Orientation.signs box19941_17_gram274_right 0 0 3 11 (-80651802862803) false = box19941_17_gram310_left := by decide +kernel

private def box19941_17_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram274_right 0 0 3 11 (-80651802862803) true).map Grid.toRows)
private def box19941_17_gram310_right : Option (Grid 12) := box19941_17_gram310_rightRows.map Grid.ofRows
private theorem box19941_17_gram310_right_eq : splitChild? row19941Orientation.signs box19941_17_gram274_right 0 0 3 11 (-80651802862803) true = box19941_17_gram310_right := by decide +kernel

private def box19941_17_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram310_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731))).map Grid.toRows)
private def box19941_17_gram311_run0 : Option (Grid 12) := box19941_17_gram311_run0Rows.map Grid.ofRows
private theorem box19941_17_gram311_run0_eq : (box19941_17_gram310_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731)) = box19941_17_gram311_run0 := by decide +kernel

private theorem box19941_17_gram311_run : box19941_17_gram310_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731) = box19941_17_gram311_run0 :=
  box19941_17_gram311_run0_eq

private def box19941_17_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram311_run0 0 0 4 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram311_left : Option (Grid 12) := box19941_17_gram311_leftRows.map Grid.ofRows
private theorem box19941_17_gram311_left_eq : splitChild? row19941Orientation.signs box19941_17_gram311_run0 0 0 4 11 (161028099272603) false = box19941_17_gram311_left := by decide +kernel

private def box19941_17_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram311_run0 0 0 4 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram311_right : Option (Grid 12) := box19941_17_gram311_rightRows.map Grid.ofRows
private theorem box19941_17_gram311_right_eq : splitChild? row19941Orientation.signs box19941_17_gram311_run0 0 0 4 11 (161028099272603) true = box19941_17_gram311_right := by decide +kernel

private def box19941_17_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram311_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_17_gram312_run0 : Option (Grid 12) := box19941_17_gram312_run0Rows.map Grid.ofRows
private theorem box19941_17_gram312_run0_eq : (box19941_17_gram311_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_17_gram312_run0 := by decide +kernel

private theorem box19941_17_gram312_run : box19941_17_gram311_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_17_gram312_run0 :=
  box19941_17_gram312_run0_eq

private def box19941_17_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram312_run0 0 0 1 11 (148589676499697) false).map Grid.toRows)
private def box19941_17_gram312_left : Option (Grid 12) := box19941_17_gram312_leftRows.map Grid.ofRows
private theorem box19941_17_gram312_left_eq : splitChild? row19941Orientation.signs box19941_17_gram312_run0 0 0 1 11 (148589676499697) false = box19941_17_gram312_left := by decide +kernel

private def box19941_17_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram312_run0 0 0 1 11 (148589676499697) true).map Grid.toRows)
private def box19941_17_gram312_right : Option (Grid 12) := box19941_17_gram312_rightRows.map Grid.ofRows
private theorem box19941_17_gram312_right_eq : splitChild? row19941Orientation.signs box19941_17_gram312_run0 0 0 1 11 (148589676499697) true = box19941_17_gram312_right := by decide +kernel

private def box19941_17_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram312_left.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b18691908184719371b7418741904174ba81b986a764a797b4b7a4a89487946194b974a67491748471b741874174ba64a797b4b7a491a487948471b741874174ba8794a974a1748471b741874184b074bab351b251b051b741))).map Grid.toRows)
private def box19941_17_gram313_run0 : Option (Grid 12) := box19941_17_gram313_run0Rows.map Grid.ofRows
private theorem box19941_17_gram313_run0_eq : (box19941_17_gram312_left.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b18691908184719371b7418741904174ba81b986a764a797b4b7a4a89487946194b974a67491748471b741874174ba64a797b4b7a491a487948471b741874174ba8794a974a1748471b741874184b074bab351b251b051b741)) = box19941_17_gram313_run0 := by decide +kernel

private def box19941_17_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram313_run0.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b18691908184719371b7418741904174ba81b986a764a797b4))).map Grid.toRows)
private def box19941_17_gram313_run32 : Option (Grid 12) := box19941_17_gram313_run32Rows.map Grid.ofRows
private theorem box19941_17_gram313_run32_eq : (box19941_17_gram313_run0.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b18691908184719371b7418741904174ba81b986a764a797b4)) = box19941_17_gram313_run32 := by decide +kernel

private def box19941_17_gram313_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram313_run32.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b07380739062869143917091))).map Grid.toRows)
private def box19941_17_gram313_run64 : Option (Grid 12) := box19941_17_gram313_run64Rows.map Grid.ofRows
private theorem box19941_17_gram313_run64_eq : (box19941_17_gram313_run32.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b07380739062869143917091)) = box19941_17_gram313_run64 := by decide +kernel

private def box19941_17_gram313_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram313_run64.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b073))).map Grid.toRows)
private def box19941_17_gram313_run96 : Option (Grid 12) := box19941_17_gram313_run96Rows.map Grid.ofRows
private theorem box19941_17_gram313_run96_eq : (box19941_17_gram313_run64.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b073)) = box19941_17_gram313_run96 := by decide +kernel

private def box19941_17_gram313_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram313_run96.bind (run row19941Orientation.signs 13 0x97219740724072302130321074ba409742962196b7a470946184))).map Grid.toRows)
private def box19941_17_gram313_run128 : Option (Grid 12) := box19941_17_gram313_run128Rows.map Grid.ofRows
private theorem box19941_17_gram313_run128_eq : (box19941_17_gram313_run96.bind (run row19941Orientation.signs 13 0x97219740724072302130321074ba409742962196b7a470946184)) = box19941_17_gram313_run128 := by decide +kernel

private theorem box19941_17_gram313_run : box19941_17_gram312_left.bind (run row19941Orientation.signs 141 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b18691908184719371b7418741904174ba81b986a764a797b4b7a4a89487946194b974a67491748471b741874174ba64a797b4b7a491a487948471b741874174ba8794a974a1748471b741874184b074bab351b251b051b741) = box19941_17_gram313_run128 :=
  run_from_eq row19941Orientation.signs 32 109 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b18691908184719371b7418741904174ba81b986a764a797b4b7a4a89487946194b974a67491748471b741874174ba64a797b4b7a491a487948471b741874174ba8794a974a1748471b741874184b074bab351b251b051b741 box19941_17_gram313_run0_eq (run_from_eq row19941Orientation.signs 32 77 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b18691908184719371b7418741904174ba81b986a764a797b4 box19941_17_gram313_run32_eq (run_from_eq row19941Orientation.signs 32 45 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b07380739062869143917091 box19941_17_gram313_run64_eq (run_from_eq row19941Orientation.signs 32 13 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b073 box19941_17_gram313_run96_eq (box19941_17_gram313_run128_eq))))

def box19941_17_gram313 : Tree 12 := .close 141 0x97219740724072302130321074ba409742962196b7a470946184917490626152605265328691849163919761b7414231502184b0819064802130612093109210321074ba61b960b9b6a764a72196b7a46184b97491749074b07380739062b6918691709184719761b7418741b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b18691908184719371b7418741904174ba81b986a764a797b4b7a4a89487946194b974a67491748471b741874174ba64a797b4b7a491a487948471b741874174ba8794a974a1748471b741874184b074bab351b251b051b741
private theorem box19941_17_gram313_checked : box19941_17_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram312_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram313_run (by decide +kernel)

private def box19941_17_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram312_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram314_run0 : Option (Grid 12) := box19941_17_gram314_run0Rows.map Grid.ofRows
private theorem box19941_17_gram314_run0_eq : (box19941_17_gram312_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram314_run0 := by decide +kernel

private theorem box19941_17_gram314_run : box19941_17_gram312_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram314_run0 :=
  box19941_17_gram314_run0_eq

def box19941_17_gram314 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram314_checked : box19941_17_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram312_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram314_run (by decide +kernel)

def box19941_17_gram312 : Tree 12 := .split 1 0x74ba 1 11 (148589676499697) box19941_17_gram313 box19941_17_gram314
private theorem box19941_17_gram312_checked : box19941_17_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram311_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram312_run box19941_17_gram312_left_eq box19941_17_gram312_right_eq box19941_17_gram313_checked box19941_17_gram314_checked

private def box19941_17_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram311_right.bind (run row19941Orientation.signs 11 0x8194917474ba84b974b997b4b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_17_gram315_run0 : Option (Grid 12) := box19941_17_gram315_run0Rows.map Grid.ofRows
private theorem box19941_17_gram315_run0_eq : (box19941_17_gram311_right.bind (run row19941Orientation.signs 11 0x8194917474ba84b974b997b4b7a4b974b783874184b0)) = box19941_17_gram315_run0 := by decide +kernel

private theorem box19941_17_gram315_run : box19941_17_gram311_right.bind (run row19941Orientation.signs 11 0x8194917474ba84b974b997b4b7a4b974b783874184b0) = box19941_17_gram315_run0 :=
  box19941_17_gram315_run0_eq

def box19941_17_gram315 : Tree 12 := .close 11 0x8194917474ba84b974b997b4b7a4b974b783874184b0
private theorem box19941_17_gram315_checked : box19941_17_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram311_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram315_run (by decide +kernel)

def box19941_17_gram311 : Tree 12 := .split 6 0xb051b73174ba81b3b153b731 4 11 (161028099272603) box19941_17_gram312 box19941_17_gram315
private theorem box19941_17_gram311_checked : box19941_17_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram310_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram311_run box19941_17_gram311_left_eq box19941_17_gram311_right_eq box19941_17_gram312_checked box19941_17_gram315_checked

private def box19941_17_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram310_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_17_gram316_run0 : Option (Grid 12) := box19941_17_gram316_run0Rows.map Grid.ofRows
private theorem box19941_17_gram316_run0_eq : (box19941_17_gram310_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_17_gram316_run0 := by decide +kernel

private theorem box19941_17_gram316_run : box19941_17_gram310_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_17_gram316_run0 :=
  box19941_17_gram316_run0_eq

private def box19941_17_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram316_run0 0 0 1 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram316_left : Option (Grid 12) := box19941_17_gram316_leftRows.map Grid.ofRows
private theorem box19941_17_gram316_left_eq : splitChild? row19941Orientation.signs box19941_17_gram316_run0 0 0 1 11 (161028099272603) false = box19941_17_gram316_left := by decide +kernel

private def box19941_17_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram316_run0 0 0 1 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram316_right : Option (Grid 12) := box19941_17_gram316_rightRows.map Grid.ofRows
private theorem box19941_17_gram316_right_eq : splitChild? row19941Orientation.signs box19941_17_gram316_run0 0 0 1 11 (161028099272603) true = box19941_17_gram316_right := by decide +kernel

private def box19941_17_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram316_left.bind (run row19941Orientation.signs 4 0x708181b0b671b051))).map Grid.toRows)
private def box19941_17_gram317_run0 : Option (Grid 12) := box19941_17_gram317_run0Rows.map Grid.ofRows
private theorem box19941_17_gram317_run0_eq : (box19941_17_gram316_left.bind (run row19941Orientation.signs 4 0x708181b0b671b051)) = box19941_17_gram317_run0 := by decide +kernel

private theorem box19941_17_gram317_run : box19941_17_gram316_left.bind (run row19941Orientation.signs 4 0x708181b0b671b051) = box19941_17_gram317_run0 :=
  box19941_17_gram317_run0_eq

private def box19941_17_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram317_run0 0 0 4 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram317_left : Option (Grid 12) := box19941_17_gram317_leftRows.map Grid.ofRows
private theorem box19941_17_gram317_left_eq : splitChild? row19941Orientation.signs box19941_17_gram317_run0 0 0 4 11 (161028099272603) false = box19941_17_gram317_left := by decide +kernel

private def box19941_17_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram317_run0 0 0 4 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram317_right : Option (Grid 12) := box19941_17_gram317_rightRows.map Grid.ofRows
private theorem box19941_17_gram317_right_eq : splitChild? row19941Orientation.signs box19941_17_gram317_run0 0 0 4 11 (161028099272603) true = box19941_17_gram317_right := by decide +kernel

private theorem box19941_17_gram318_run : box19941_17_gram317_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram317_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram317_left

private def box19941_17_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram317_left 0 0 3 11 (-51712890525247) false).map Grid.toRows)
private def box19941_17_gram318_left : Option (Grid 12) := box19941_17_gram318_leftRows.map Grid.ofRows
private theorem box19941_17_gram318_left_eq : splitChild? row19941Orientation.signs box19941_17_gram317_left 0 0 3 11 (-51712890525247) false = box19941_17_gram318_left := by decide +kernel

private def box19941_17_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram317_left 0 0 3 11 (-51712890525247) true).map Grid.toRows)
private def box19941_17_gram318_right : Option (Grid 12) := box19941_17_gram318_rightRows.map Grid.ofRows
private theorem box19941_17_gram318_right_eq : splitChild? row19941Orientation.signs box19941_17_gram317_left 0 0 3 11 (-51712890525247) true = box19941_17_gram318_right := by decide +kernel

private def box19941_17_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram318_left.bind (run row19941Orientation.signs 2 0xa2b5b253))).map Grid.toRows)
private def box19941_17_gram319_run0 : Option (Grid 12) := box19941_17_gram319_run0Rows.map Grid.ofRows
private theorem box19941_17_gram319_run0_eq : (box19941_17_gram318_left.bind (run row19941Orientation.signs 2 0xa2b5b253)) = box19941_17_gram319_run0 := by decide +kernel

private theorem box19941_17_gram319_run : box19941_17_gram318_left.bind (run row19941Orientation.signs 2 0xa2b5b253) = box19941_17_gram319_run0 :=
  box19941_17_gram319_run0_eq

private def box19941_17_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram319_run0 0 0 1 11 (137985745758451) false).map Grid.toRows)
private def box19941_17_gram319_left : Option (Grid 12) := box19941_17_gram319_leftRows.map Grid.ofRows
private theorem box19941_17_gram319_left_eq : splitChild? row19941Orientation.signs box19941_17_gram319_run0 0 0 1 11 (137985745758451) false = box19941_17_gram319_left := by decide +kernel

private def box19941_17_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram319_run0 0 0 1 11 (137985745758451) true).map Grid.toRows)
private def box19941_17_gram319_right : Option (Grid 12) := box19941_17_gram319_rightRows.map Grid.ofRows
private theorem box19941_17_gram319_right_eq : splitChild? row19941Orientation.signs box19941_17_gram319_run0 0 0 1 11 (137985745758451) true = box19941_17_gram319_right := by decide +kernel

private def box19941_17_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram319_left.bind (run row19941Orientation.signs 32 0x72919261726121306120321061b921b9b6a7b974917492b360b39783a653b6326532b671b7416120321074ba63b993b8b6a7b974a67487b3a5b3b74174baa3b76032b7412130321074ba21b5a5b1b74174baa1b4b721))).map Grid.toRows)
private def box19941_17_gram320_run0 : Option (Grid 12) := box19941_17_gram320_run0Rows.map Grid.ofRows
private theorem box19941_17_gram320_run0_eq : (box19941_17_gram319_left.bind (run row19941Orientation.signs 32 0x72919261726121306120321061b921b9b6a7b974917492b360b39783a653b6326532b671b7416120321074ba63b993b8b6a7b974a67487b3a5b3b74174baa3b76032b7412130321074ba21b5a5b1b74174baa1b4b721)) = box19941_17_gram320_run0 := by decide +kernel

private def box19941_17_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram320_run0.bind (run row19941Orientation.signs 11 0x72919261726121306120321061b921b9b6a7b9749174))).map Grid.toRows)
private def box19941_17_gram320_run32 : Option (Grid 12) := box19941_17_gram320_run32Rows.map Grid.ofRows
private theorem box19941_17_gram320_run32_eq : (box19941_17_gram320_run0.bind (run row19941Orientation.signs 11 0x72919261726121306120321061b921b9b6a7b9749174)) = box19941_17_gram320_run32 := by decide +kernel

private theorem box19941_17_gram320_run : box19941_17_gram319_left.bind (run row19941Orientation.signs 43 0x72919261726121306120321061b921b9b6a7b974917492b360b39783a653b6326532b671b7416120321074ba63b993b8b6a7b974a67487b3a5b3b74174baa3b76032b7412130321074ba21b5a5b1b74174baa1b4b721) = box19941_17_gram320_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x72919261726121306120321061b921b9b6a7b974917492b360b39783a653b6326532b671b7416120321074ba63b993b8b6a7b974a67487b3a5b3b74174baa3b76032b7412130321074ba21b5a5b1b74174baa1b4b721 box19941_17_gram320_run0_eq (box19941_17_gram320_run32_eq)

def box19941_17_gram320 : Tree 12 := .close 43 0x72919261726121306120321061b921b9b6a7b974917492b360b39783a653b6326532b671b7416120321074ba63b993b8b6a7b974a67487b3a5b3b74174baa3b76032b7412130321074ba21b5a5b1b74174baa1b4b721
private theorem box19941_17_gram320_checked : box19941_17_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram319_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram320_run (by decide +kernel)

private def box19941_17_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram319_right.bind (run row19941Orientation.signs 32 0xa043a362431063b84097a2969074a9b3a6b3a2b390b2b63263914391b9817081b67193719271b74190419731903174ba93b8a3b7b6a7b974a974a67491749783b741874184b074ba93b89184b974b0818471b741874184b074ba81b3b051b731))).map Grid.toRows)
private def box19941_17_gram321_run0 : Option (Grid 12) := box19941_17_gram321_run0Rows.map Grid.ofRows
private theorem box19941_17_gram321_run0_eq : (box19941_17_gram319_right.bind (run row19941Orientation.signs 32 0xa043a362431063b84097a2969074a9b3a6b3a2b390b2b63263914391b9817081b67193719271b74190419731903174ba93b8a3b7b6a7b974a974a67491749783b741874184b074ba93b89184b974b0818471b741874184b074ba81b3b051b731)) = box19941_17_gram321_run0 := by decide +kernel

private def box19941_17_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram321_run0.bind (run row19941Orientation.signs 16 0xa043a362431063b84097a2969074a9b3a6b3a2b390b2b63263914391b9817081))).map Grid.toRows)
private def box19941_17_gram321_run32 : Option (Grid 12) := box19941_17_gram321_run32Rows.map Grid.ofRows
private theorem box19941_17_gram321_run32_eq : (box19941_17_gram321_run0.bind (run row19941Orientation.signs 16 0xa043a362431063b84097a2969074a9b3a6b3a2b390b2b63263914391b9817081)) = box19941_17_gram321_run32 := by decide +kernel

private theorem box19941_17_gram321_run : box19941_17_gram319_right.bind (run row19941Orientation.signs 48 0xa043a362431063b84097a2969074a9b3a6b3a2b390b2b63263914391b9817081b67193719271b74190419731903174ba93b8a3b7b6a7b974a974a67491749783b741874184b074ba93b89184b974b0818471b741874184b074ba81b3b051b731) = box19941_17_gram321_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0xa043a362431063b84097a2969074a9b3a6b3a2b390b2b63263914391b9817081b67193719271b74190419731903174ba93b8a3b7b6a7b974a974a67491749783b741874184b074ba93b89184b974b0818471b741874184b074ba81b3b051b731 box19941_17_gram321_run0_eq (box19941_17_gram321_run32_eq)

def box19941_17_gram321 : Tree 12 := .close 48 0xa043a362431063b84097a2969074a9b3a6b3a2b390b2b63263914391b9817081b67193719271b74190419731903174ba93b8a3b7b6a7b974a974a67491749783b741874184b074ba93b89184b974b0818471b741874184b074ba81b3b051b731
private theorem box19941_17_gram321_checked : box19941_17_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram319_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram321_run (by decide +kernel)

def box19941_17_gram319 : Tree 12 := .split 2 0xa2b5b253 1 11 (137985745758451) box19941_17_gram320 box19941_17_gram321
private theorem box19941_17_gram319_checked : box19941_17_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram318_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram319_run box19941_17_gram319_left_eq box19941_17_gram319_right_eq box19941_17_gram320_checked box19941_17_gram321_checked

private def box19941_17_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram318_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_17_gram322_run0 : Option (Grid 12) := box19941_17_gram322_run0Rows.map Grid.ofRows
private theorem box19941_17_gram322_run0_eq : (box19941_17_gram318_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_17_gram322_run0 := by decide +kernel

private theorem box19941_17_gram322_run : box19941_17_gram318_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_17_gram322_run0 :=
  box19941_17_gram322_run0_eq

def box19941_17_gram322 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_17_gram322_checked : box19941_17_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram318_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram322_run (by decide +kernel)

def box19941_17_gram318 : Tree 12 := .split 0 0x0 3 11 (-51712890525247) box19941_17_gram319 box19941_17_gram322
private theorem box19941_17_gram318_checked : box19941_17_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram317_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram318_run box19941_17_gram318_left_eq box19941_17_gram318_right_eq box19941_17_gram319_checked box19941_17_gram322_checked

private def box19941_17_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram317_right.bind (run row19941Orientation.signs 2 0xb9a484b0))).map Grid.toRows)
private def box19941_17_gram323_run0 : Option (Grid 12) := box19941_17_gram323_run0Rows.map Grid.ofRows
private theorem box19941_17_gram323_run0_eq : (box19941_17_gram317_right.bind (run row19941Orientation.signs 2 0xb9a484b0)) = box19941_17_gram323_run0 := by decide +kernel

private theorem box19941_17_gram323_run : box19941_17_gram317_right.bind (run row19941Orientation.signs 2 0xb9a484b0) = box19941_17_gram323_run0 :=
  box19941_17_gram323_run0_eq

private def box19941_17_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram323_run0 0 0 3 11 (-51712890525247) false).map Grid.toRows)
private def box19941_17_gram323_left : Option (Grid 12) := box19941_17_gram323_leftRows.map Grid.ofRows
private theorem box19941_17_gram323_left_eq : splitChild? row19941Orientation.signs box19941_17_gram323_run0 0 0 3 11 (-51712890525247) false = box19941_17_gram323_left := by decide +kernel

private def box19941_17_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram323_run0 0 0 3 11 (-51712890525247) true).map Grid.toRows)
private def box19941_17_gram323_right : Option (Grid 12) := box19941_17_gram323_rightRows.map Grid.ofRows
private theorem box19941_17_gram323_right_eq : splitChild? row19941Orientation.signs box19941_17_gram323_run0 0 0 3 11 (-51712890525247) true = box19941_17_gram323_right := by decide +kernel

private def box19941_17_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram323_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_17_gram324_run0 : Option (Grid 12) := box19941_17_gram324_run0Rows.map Grid.ofRows
private theorem box19941_17_gram324_run0_eq : (box19941_17_gram323_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_17_gram324_run0 := by decide +kernel

private theorem box19941_17_gram324_run : box19941_17_gram323_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_17_gram324_run0 :=
  box19941_17_gram324_run0_eq

private def box19941_17_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram324_run0 0 0 4 11 (184070452786755) false).map Grid.toRows)
private def box19941_17_gram324_left : Option (Grid 12) := box19941_17_gram324_leftRows.map Grid.ofRows
private theorem box19941_17_gram324_left_eq : splitChild? row19941Orientation.signs box19941_17_gram324_run0 0 0 4 11 (184070452786755) false = box19941_17_gram324_left := by decide +kernel

private def box19941_17_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram324_run0 0 0 4 11 (184070452786755) true).map Grid.toRows)
private def box19941_17_gram324_right : Option (Grid 12) := box19941_17_gram324_rightRows.map Grid.ofRows
private theorem box19941_17_gram324_right_eq : splitChild? row19941Orientation.signs box19941_17_gram324_run0 0 0 4 11 (184070452786755) true = box19941_17_gram324_right := by decide +kernel

private def box19941_17_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram324_left.bind (run row19941Orientation.signs 12 0x91a7a97491749783874174bab74174ba93b8a9b4a1b4b984))).map Grid.toRows)
private def box19941_17_gram325_run0 : Option (Grid 12) := box19941_17_gram325_run0Rows.map Grid.ofRows
private theorem box19941_17_gram325_run0_eq : (box19941_17_gram324_left.bind (run row19941Orientation.signs 12 0x91a7a97491749783874174bab74174ba93b8a9b4a1b4b984)) = box19941_17_gram325_run0 := by decide +kernel

private theorem box19941_17_gram325_run : box19941_17_gram324_left.bind (run row19941Orientation.signs 12 0x91a7a97491749783874174bab74174ba93b8a9b4a1b4b984) = box19941_17_gram325_run0 :=
  box19941_17_gram325_run0_eq

def box19941_17_gram325 : Tree 12 := .close 12 0x91a7a97491749783874174bab74174ba93b8a9b4a1b4b984
private theorem box19941_17_gram325_checked : box19941_17_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram324_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram325_run (by decide +kernel)

private def box19941_17_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram324_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_17_gram326_run0 : Option (Grid 12) := box19941_17_gram326_run0Rows.map Grid.ofRows
private theorem box19941_17_gram326_run0_eq : (box19941_17_gram324_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_17_gram326_run0 := by decide +kernel

private theorem box19941_17_gram326_run : box19941_17_gram324_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_17_gram326_run0 :=
  box19941_17_gram326_run0_eq

def box19941_17_gram326 : Tree 12 := .close 1 0xb084
private theorem box19941_17_gram326_checked : box19941_17_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram324_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram326_run (by decide +kernel)

def box19941_17_gram324 : Tree 12 := .split 1 0xb731 4 11 (184070452786755) box19941_17_gram325 box19941_17_gram326
private theorem box19941_17_gram324_checked : box19941_17_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram323_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram324_run box19941_17_gram324_left_eq box19941_17_gram324_right_eq box19941_17_gram325_checked box19941_17_gram326_checked

private def box19941_17_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram323_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253))).map Grid.toRows)
private def box19941_17_gram327_run0 : Option (Grid 12) := box19941_17_gram327_run0Rows.map Grid.ofRows
private theorem box19941_17_gram327_run0_eq : (box19941_17_gram323_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253)) = box19941_17_gram327_run0 := by decide +kernel

private theorem box19941_17_gram327_run : box19941_17_gram323_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253) = box19941_17_gram327_run0 :=
  box19941_17_gram327_run0_eq

def box19941_17_gram327 : Tree 12 := .close 9 0xb362b652653232b063b993b8b683b083b253
private theorem box19941_17_gram327_checked : box19941_17_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram323_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram327_run (by decide +kernel)

def box19941_17_gram323 : Tree 12 := .split 2 0xb9a484b0 3 11 (-51712890525247) box19941_17_gram324 box19941_17_gram327
private theorem box19941_17_gram323_checked : box19941_17_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram317_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram323_run box19941_17_gram323_left_eq box19941_17_gram323_right_eq box19941_17_gram324_checked box19941_17_gram327_checked

def box19941_17_gram317 : Tree 12 := .split 4 0x708181b0b671b051 4 11 (161028099272603) box19941_17_gram318 box19941_17_gram323
private theorem box19941_17_gram317_checked : box19941_17_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram316_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram317_run box19941_17_gram317_left_eq box19941_17_gram317_right_eq box19941_17_gram318_checked box19941_17_gram323_checked

private theorem box19941_17_gram328_run : box19941_17_gram316_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram316_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram316_right

private def box19941_17_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram316_right 0 0 4 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram328_left : Option (Grid 12) := box19941_17_gram328_leftRows.map Grid.ofRows
private theorem box19941_17_gram328_left_eq : splitChild? row19941Orientation.signs box19941_17_gram316_right 0 0 4 11 (161028099272603) false = box19941_17_gram328_left := by decide +kernel

private def box19941_17_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram316_right 0 0 4 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram328_right : Option (Grid 12) := box19941_17_gram328_rightRows.map Grid.ofRows
private theorem box19941_17_gram328_right_eq : splitChild? row19941Orientation.signs box19941_17_gram316_right 0 0 4 11 (161028099272603) true = box19941_17_gram328_right := by decide +kernel

private def box19941_17_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram328_left.bind (run row19941Orientation.signs 23 0xb031b386b6326381b652615265326381615265326381615265326381618361526532638181b3b253b341435154b1))).map Grid.toRows)
private def box19941_17_gram329_run0 : Option (Grid 12) := box19941_17_gram329_run0Rows.map Grid.ofRows
private theorem box19941_17_gram329_run0_eq : (box19941_17_gram328_left.bind (run row19941Orientation.signs 23 0xb031b386b6326381b652615265326381615265326381615265326381618361526532638181b3b253b341435154b1)) = box19941_17_gram329_run0 := by decide +kernel

private theorem box19941_17_gram329_run : box19941_17_gram328_left.bind (run row19941Orientation.signs 23 0xb031b386b6326381b652615265326381615265326381615265326381618361526532638181b3b253b341435154b1) = box19941_17_gram329_run0 :=
  box19941_17_gram329_run0_eq

def box19941_17_gram329 : Tree 12 := .close 23 0xb031b386b6326381b652615265326381615265326381615265326381618361526532638181b3b253b341435154b1
private theorem box19941_17_gram329_checked : box19941_17_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram328_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram329_run (by decide +kernel)

private def box19941_17_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram328_right.bind (run row19941Orientation.signs 1 0x41b8))).map Grid.toRows)
private def box19941_17_gram330_run0 : Option (Grid 12) := box19941_17_gram330_run0Rows.map Grid.ofRows
private theorem box19941_17_gram330_run0_eq : (box19941_17_gram328_right.bind (run row19941Orientation.signs 1 0x41b8)) = box19941_17_gram330_run0 := by decide +kernel

private theorem box19941_17_gram330_run : box19941_17_gram328_right.bind (run row19941Orientation.signs 1 0x41b8) = box19941_17_gram330_run0 :=
  box19941_17_gram330_run0_eq

def box19941_17_gram330 : Tree 12 := .close 1 0x41b8
private theorem box19941_17_gram330_checked : box19941_17_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram328_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram330_run (by decide +kernel)

def box19941_17_gram328 : Tree 12 := .split 0 0x0 4 11 (161028099272603) box19941_17_gram329 box19941_17_gram330
private theorem box19941_17_gram328_checked : box19941_17_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram316_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram328_run box19941_17_gram328_left_eq box19941_17_gram328_right_eq box19941_17_gram329_checked box19941_17_gram330_checked

def box19941_17_gram316 : Tree 12 := .split 1 0xb083 1 11 (161028099272603) box19941_17_gram317 box19941_17_gram328
private theorem box19941_17_gram316_checked : box19941_17_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram310_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram316_run box19941_17_gram316_left_eq box19941_17_gram316_right_eq box19941_17_gram317_checked box19941_17_gram328_checked

def box19941_17_gram310 : Tree 12 := .split 0 0x0 3 11 (-80651802862803) box19941_17_gram311 box19941_17_gram316
theorem box19941_17_gram310_checked : box19941_17_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram274_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram310_run box19941_17_gram310_left_eq box19941_17_gram310_right_eq box19941_17_gram311_checked box19941_17_gram316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
