module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram89_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_14_gram117_run0 : Option (Grid 12) := box19941_14_gram117_run0Rows.map Grid.ofRows
private theorem box19941_14_gram117_run0_eq : (box19941_14_gram89_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_14_gram117_run0 := by decide +kernel

private theorem box19941_14_gram117_run : box19941_14_gram89_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_14_gram117_run0 :=
  box19941_14_gram117_run0_eq

private def box19941_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram117_run0 0 0 3 11 (-148790465254360) false).map Grid.toRows)
private def box19941_14_gram117_left : Option (Grid 12) := box19941_14_gram117_leftRows.map Grid.ofRows
private theorem box19941_14_gram117_left_eq : splitChild? row19941Orientation.signs box19941_14_gram117_run0 0 0 3 11 (-148790465254360) false = box19941_14_gram117_left := by decide +kernel

private def box19941_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram117_run0 0 0 3 11 (-148790465254360) true).map Grid.toRows)
private def box19941_14_gram117_right : Option (Grid 12) := box19941_14_gram117_rightRows.map Grid.ofRows
private theorem box19941_14_gram117_right_eq : splitChild? row19941Orientation.signs box19941_14_gram117_run0 0 0 3 11 (-148790465254360) true = box19941_14_gram117_right := by decide +kernel

private def box19941_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram117_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram118_run0 : Option (Grid 12) := box19941_14_gram118_run0Rows.map Grid.ofRows
private theorem box19941_14_gram118_run0_eq : (box19941_14_gram117_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram118_run0 := by decide +kernel

private theorem box19941_14_gram118_run : box19941_14_gram117_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram118_run0 :=
  box19941_14_gram118_run0_eq

def box19941_14_gram118 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram118_checked : box19941_14_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram118_run (by decide +kernel)

private theorem box19941_14_gram119_run : box19941_14_gram117_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram117_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram117_right

private def box19941_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram117_right 0 0 1 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram119_left : Option (Grid 12) := box19941_14_gram119_leftRows.map Grid.ofRows
private theorem box19941_14_gram119_left_eq : splitChild? row19941Orientation.signs box19941_14_gram117_right 0 0 1 11 (90676120585678) false = box19941_14_gram119_left := by decide +kernel

private def box19941_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram117_right 0 0 1 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram119_right : Option (Grid 12) := box19941_14_gram119_rightRows.map Grid.ofRows
private theorem box19941_14_gram119_right_eq : splitChild? row19941Orientation.signs box19941_14_gram117_right 0 0 1 11 (90676120585678) true = box19941_14_gram119_right := by decide +kernel

private def box19941_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram119_left.bind (run row19941Orientation.signs 13 0xb47174bab7a474b1b471b74174bab471b74174bab74174bab741))).map Grid.toRows)
private def box19941_14_gram120_run0 : Option (Grid 12) := box19941_14_gram120_run0Rows.map Grid.ofRows
private theorem box19941_14_gram120_run0_eq : (box19941_14_gram119_left.bind (run row19941Orientation.signs 13 0xb47174bab7a474b1b471b74174bab471b74174bab74174bab741)) = box19941_14_gram120_run0 := by decide +kernel

private theorem box19941_14_gram120_run : box19941_14_gram119_left.bind (run row19941Orientation.signs 13 0xb47174bab7a474b1b471b74174bab471b74174bab74174bab741) = box19941_14_gram120_run0 :=
  box19941_14_gram120_run0_eq

def box19941_14_gram120 : Tree 12 := .close 13 0xb47174bab7a474b1b471b74174bab471b74174bab74174bab741
private theorem box19941_14_gram120_checked : box19941_14_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram119_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram120_run (by decide +kernel)

private def box19941_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram119_right.bind (run row19941Orientation.signs 32 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b150b1b691908160819761873142314031b9806180b6a7b265b674a674917487b381b361b371838173b073807390626052653263b143b192b150b186919781b3419041873164b0b6a761b4a674917487b381b361b370b3b07343b1b34164b0b6a797b491a4b974a974a674403174ba86b9a1b470b4b97443b1b671b251b731b031))).map Grid.toRows)
private def box19941_14_gram121_run0 : Option (Grid 12) := box19941_14_gram121_run0Rows.map Grid.ofRows
private theorem box19941_14_gram121_run0_eq : (box19941_14_gram119_right.bind (run row19941Orientation.signs 32 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b150b1b691908160819761873142314031b9806180b6a7b265b674a674917487b381b361b371838173b073807390626052653263b143b192b150b186919781b3419041873164b0b6a761b4a674917487b381b361b370b3b07343b1b34164b0b6a797b491a4b974a974a674403174ba86b9a1b470b4b97443b1b671b251b731b031)) = box19941_14_gram121_run0 := by decide +kernel

private def box19941_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram121_run0.bind (run row19941Orientation.signs 32 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b150b1b691908160819761873142314031b9806180b6a7b265b674a674917487b381b361b371838173b073807390626052653263b143b192b150b186919781b341))).map Grid.toRows)
private def box19941_14_gram121_run32 : Option (Grid 12) := box19941_14_gram121_run32Rows.map Grid.ofRows
private theorem box19941_14_gram121_run32_eq : (box19941_14_gram121_run0.bind (run row19941Orientation.signs 32 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b150b1b691908160819761873142314031b9806180b6a7b265b674a674917487b381b361b371838173b073807390626052653263b143b192b150b186919781b341)) = box19941_14_gram121_run32 := by decide +kernel

private def box19941_14_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram121_run32.bind (run row19941Orientation.signs 22 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b1))).map Grid.toRows)
private def box19941_14_gram121_run64 : Option (Grid 12) := box19941_14_gram121_run64Rows.map Grid.ofRows
private theorem box19941_14_gram121_run64_eq : (box19941_14_gram121_run32.bind (run row19941Orientation.signs 22 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b1)) = box19941_14_gram121_run64 := by decide +kernel

private theorem box19941_14_gram121_run : box19941_14_gram119_right.bind (run row19941Orientation.signs 86 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b150b1b691908160819761873142314031b9806180b6a7b265b674a674917487b381b361b371838173b073807390626052653263b143b192b150b186919781b3419041873164b0b6a761b4a674917487b381b361b370b3b07343b1b34164b0b6a797b491a4b974a974a674403174ba86b9a1b470b4b97443b1b671b251b731b031) = box19941_14_gram121_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b150b1b691908160819761873142314031b9806180b6a7b265b674a674917487b381b361b371838173b073807390626052653263b143b192b150b186919781b3419041873164b0b6a761b4a674917487b381b361b370b3b07343b1b34164b0b6a797b491a4b974a974a674403174ba86b9a1b470b4b97443b1b671b251b731b031 box19941_14_gram121_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b150b1b691908160819761873142314031b9806180b6a7b265b674a674917487b381b361b371838173b073807390626052653263b143b192b150b186919781b341 box19941_14_gram121_run32_eq (box19941_14_gram121_run64_eq))

def box19941_14_gram121 : Tree 12 := .close 86 0x97219180974072407230213032104296219661b561b47094917471838173807390626052653264b163b192b150b1b691908160819761873142314031b9806180b6a7b265b674a674917487b381b361b371838173b073807390626052653263b143b192b150b186919781b3419041873164b0b6a761b4a674917487b381b361b370b3b07343b1b34164b0b6a797b491a4b974a974a674403174ba86b9a1b470b4b97443b1b671b251b731b031
private theorem box19941_14_gram121_checked : box19941_14_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram119_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram121_run (by decide +kernel)

def box19941_14_gram119 : Tree 12 := .split 0 0x0 1 11 (90676120585678) box19941_14_gram120 box19941_14_gram121
private theorem box19941_14_gram119_checked : box19941_14_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram117_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram119_run box19941_14_gram119_left_eq box19941_14_gram119_right_eq box19941_14_gram120_checked box19941_14_gram121_checked

def box19941_14_gram117 : Tree 12 := .split 1 0x74ba 3 11 (-148790465254360) box19941_14_gram118 box19941_14_gram119
theorem box19941_14_gram117_checked : box19941_14_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram117_run box19941_14_gram117_left_eq box19941_14_gram117_right_eq box19941_14_gram118_checked box19941_14_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
