module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram105_right.bind (run row19941Orientation.signs 21 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_13_gram135_run0 : Option (Grid 12) := box19941_13_gram135_run0Rows.map Grid.ofRows
private theorem box19941_13_gram135_run0_eq : (box19941_13_gram105_right.bind (run row19941Orientation.signs 21 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174ba)) = box19941_13_gram135_run0 := by decide +kernel

private theorem box19941_13_gram135_run : box19941_13_gram105_right.bind (run row19941Orientation.signs 21 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174ba) = box19941_13_gram135_run0 :=
  box19941_13_gram135_run0_eq

private def box19941_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram135_run0 0 0 3 11 (-148893624089135) false).map Grid.toRows)
private def box19941_13_gram135_left : Option (Grid 12) := box19941_13_gram135_leftRows.map Grid.ofRows
private theorem box19941_13_gram135_left_eq : splitChild? row19941Orientation.signs box19941_13_gram135_run0 0 0 3 11 (-148893624089135) false = box19941_13_gram135_left := by decide +kernel

private def box19941_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram135_run0 0 0 3 11 (-148893624089135) true).map Grid.toRows)
private def box19941_13_gram135_right : Option (Grid 12) := box19941_13_gram135_rightRows.map Grid.ofRows
private theorem box19941_13_gram135_right_eq : splitChild? row19941Orientation.signs box19941_13_gram135_run0 0 0 3 11 (-148893624089135) true = box19941_13_gram135_right := by decide +kernel

private def box19941_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram135_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram136_run0 : Option (Grid 12) := box19941_13_gram136_run0Rows.map Grid.ofRows
private theorem box19941_13_gram136_run0_eq : (box19941_13_gram135_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram136_run0 := by decide +kernel

private theorem box19941_13_gram136_run : box19941_13_gram135_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram136_run0 :=
  box19941_13_gram136_run0_eq

def box19941_13_gram136 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram136_checked : box19941_13_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram136_run (by decide +kernel)

private def box19941_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram135_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741))).map Grid.toRows)
private def box19941_13_gram137_run0 : Option (Grid 12) := box19941_13_gram137_run0Rows.map Grid.ofRows
private theorem box19941_13_gram137_run0_eq : (box19941_13_gram135_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741)) = box19941_13_gram137_run0 := by decide +kernel

private theorem box19941_13_gram137_run : box19941_13_gram135_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741) = box19941_13_gram137_run0 :=
  box19941_13_gram137_run0_eq

private def box19941_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram137_run0 0 0 1 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram137_left : Option (Grid 12) := box19941_13_gram137_leftRows.map Grid.ofRows
private theorem box19941_13_gram137_left_eq : splitChild? row19941Orientation.signs box19941_13_gram137_run0 0 0 1 11 (90268420643304) false = box19941_13_gram137_left := by decide +kernel

private def box19941_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram137_run0 0 0 1 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram137_right : Option (Grid 12) := box19941_13_gram137_rightRows.map Grid.ofRows
private theorem box19941_13_gram137_right_eq : splitChild? row19941Orientation.signs box19941_13_gram137_run0 0 0 1 11 (90268420643304) true = box19941_13_gram137_right := by decide +kernel

private def box19941_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram137_left.bind (run row19941Orientation.signs 20 0xb1a7a1b471b4b7a4b17474b1b471b74174ba71baa1b4b7a474b1b471b74174ba71baa1b474b1b741))).map Grid.toRows)
private def box19941_13_gram138_run0 : Option (Grid 12) := box19941_13_gram138_run0Rows.map Grid.ofRows
private theorem box19941_13_gram138_run0_eq : (box19941_13_gram137_left.bind (run row19941Orientation.signs 20 0xb1a7a1b471b4b7a4b17474b1b471b74174ba71baa1b4b7a474b1b471b74174ba71baa1b474b1b741)) = box19941_13_gram138_run0 := by decide +kernel

private theorem box19941_13_gram138_run : box19941_13_gram137_left.bind (run row19941Orientation.signs 20 0xb1a7a1b471b4b7a4b17474b1b471b74174ba71baa1b4b7a474b1b471b74174ba71baa1b474b1b741) = box19941_13_gram138_run0 :=
  box19941_13_gram138_run0_eq

def box19941_13_gram138 : Tree 12 := .close 20 0xb1a7a1b471b4b7a4b17474b1b471b74174ba71baa1b4b7a474b1b471b74174ba71baa1b474b1b741
private theorem box19941_13_gram138_checked : box19941_13_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram138_run (by decide +kernel)

private def box19941_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram137_right.bind (run row19941Orientation.signs 32 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081b6719271976161b46152653264b163b186919081b671b3419041873161b491747183817380736152653263b1b671403164b06120b6a79184a674605243b150b184718731403184b064b0b6a7a67487b381b370b371838173b073b34164b086b9b6a797b4b974a67487b381b3b07343b1b341403174ba70b443b1b671b731b031))).map Grid.toRows)
private def box19941_13_gram139_run0 : Option (Grid 12) := box19941_13_gram139_run0Rows.map Grid.ofRows
private theorem box19941_13_gram139_run0_eq : (box19941_13_gram137_right.bind (run row19941Orientation.signs 32 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081b6719271976161b46152653264b163b186919081b671b3419041873161b491747183817380736152653263b1b671403164b06120b6a79184a674605243b150b184718731403184b064b0b6a7a67487b381b370b371838173b073b34164b086b9b6a797b4b974a67487b381b3b07343b1b341403174ba70b443b1b671b731b031)) = box19941_13_gram139_run0 := by decide +kernel

private def box19941_13_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram139_run0.bind (run row19941Orientation.signs 32 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081b6719271976161b46152653264b163b186919081b671b3419041873161b491747183817380736152653263b1b671403164b06120b6a79184a674605243b150b1))).map Grid.toRows)
private def box19941_13_gram139_run32 : Option (Grid 12) := box19941_13_gram139_run32Rows.map Grid.ofRows
private theorem box19941_13_gram139_run32_eq : (box19941_13_gram139_run0.bind (run row19941Orientation.signs 32 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081b6719271976161b46152653264b163b186919081b671b3419041873161b491747183817380736152653263b1b671403164b06120b6a79184a674605243b150b1)) = box19941_13_gram139_run32 := by decide +kernel

private def box19941_13_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram139_run32.bind (run row19941Orientation.signs 32 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081))).map Grid.toRows)
private def box19941_13_gram139_run64 : Option (Grid 12) := box19941_13_gram139_run64Rows.map Grid.ofRows
private theorem box19941_13_gram139_run64_eq : (box19941_13_gram139_run32.bind (run row19941Orientation.signs 32 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081)) = box19941_13_gram139_run64 := by decide +kernel

private def box19941_13_gram139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram139_run64.bind (run row19941Orientation.signs 13 0x931093b8917490749062605292b1b961b2515021b98097402130))).map Grid.toRows)
private def box19941_13_gram139_run96 : Option (Grid 12) := box19941_13_gram139_run96Rows.map Grid.ofRows
private theorem box19941_13_gram139_run96_eq : (box19941_13_gram139_run64.bind (run row19941Orientation.signs 13 0x931093b8917490749062605292b1b961b2515021b98097402130)) = box19941_13_gram139_run96 := by decide +kernel

private theorem box19941_13_gram139_run : box19941_13_gram137_right.bind (run row19941Orientation.signs 109 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081b6719271976161b46152653264b163b186919081b671b3419041873161b491747183817380736152653263b1b671403164b06120b6a79184a674605243b150b184718731403184b064b0b6a7a67487b381b370b371838173b073b34164b086b9b6a797b4b974a67487b381b3b07343b1b341403174ba70b443b1b671b731b031) = box19941_13_gram139_run96 :=
  run_from_eq row19941Orientation.signs 32 77 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081b6719271976161b46152653264b163b186919081b671b3419041873161b491747183817380736152653263b1b671403164b06120b6a79184a674605243b150b184718731403184b064b0b6a7a67487b381b370b371838173b073b34164b086b9b6a797b4b974a67487b381b3b07343b1b341403174ba70b443b1b671b731b031 box19941_13_gram139_run0_eq (run_from_eq row19941Orientation.signs 32 45 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081b6719271976161b46152653264b163b186919081b671b3419041873161b491747183817380736152653263b1b671403164b06120b6a79184a674605243b150b1 box19941_13_gram139_run32_eq (run_from_eq row19941Orientation.signs 32 13 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081 box19941_13_gram139_run64_eq (box19941_13_gram139_run96_eq)))

def box19941_13_gram139 : Tree 12 := .close 109 0x931093b8917490749062605292b1b961b2515021b9809740213061203210219661b460949174906261526052653264b163b192b150b1b69190819761b980b26561b46094917490748173b073807390626152653264b163b16081b6719271976161b46152653264b163b186919081b671b3419041873161b491747183817380736152653263b1b671403164b06120b6a79184a674605243b150b184718731403184b064b0b6a7a67487b381b370b371838173b073b34164b086b9b6a797b4b974a67487b381b3b07343b1b341403174ba70b443b1b671b731b031
private theorem box19941_13_gram139_checked : box19941_13_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram139_run (by decide +kernel)

def box19941_13_gram137 : Tree 12 := .split 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741 1 11 (90268420643304) box19941_13_gram138 box19941_13_gram139
private theorem box19941_13_gram137_checked : box19941_13_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram135_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram137_run box19941_13_gram137_left_eq box19941_13_gram137_right_eq box19941_13_gram138_checked box19941_13_gram139_checked

def box19941_13_gram135 : Tree 12 := .split 21 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174ba 3 11 (-148893624089135) box19941_13_gram136 box19941_13_gram137
theorem box19941_13_gram135_checked : box19941_13_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram135_run box19941_13_gram135_left_eq box19941_13_gram135_right_eq box19941_13_gram136_checked box19941_13_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
