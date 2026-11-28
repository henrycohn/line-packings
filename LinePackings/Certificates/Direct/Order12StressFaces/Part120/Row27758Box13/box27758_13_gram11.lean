module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

/-! # Gram checks for row 27758 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram1_right.bind (run row27758Orientation.signs 2 0x85418193))).map Grid.toRows)
private def box27758_13_gram11_run0 : Option (Grid 12) := box27758_13_gram11_run0Rows.map Grid.ofRows
private theorem box27758_13_gram11_run0_eq : (box27758_13_gram1_right.bind (run row27758Orientation.signs 2 0x85418193)) = box27758_13_gram11_run0 := by decide +kernel

private theorem box27758_13_gram11_run : box27758_13_gram1_right.bind (run row27758Orientation.signs 2 0x85418193) = box27758_13_gram11_run0 :=
  box27758_13_gram11_run0_eq

private def box27758_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram11_run0 0 0 4 6 (-164640929912197) false).map Grid.toRows)
private def box27758_13_gram11_left : Option (Grid 12) := box27758_13_gram11_leftRows.map Grid.ofRows
private theorem box27758_13_gram11_left_eq : splitChild? row27758Orientation.signs box27758_13_gram11_run0 0 0 4 6 (-164640929912197) false = box27758_13_gram11_left := by decide +kernel

private def box27758_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram11_run0 0 0 4 6 (-164640929912197) true).map Grid.toRows)
private def box27758_13_gram11_right : Option (Grid 12) := box27758_13_gram11_rightRows.map Grid.ofRows
private theorem box27758_13_gram11_right_eq : splitChild? row27758Orientation.signs box27758_13_gram11_run0 0 0 4 6 (-164640929912197) true = box27758_13_gram11_right := by decide +kernel

private def box27758_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram11_left.bind (run row27758Orientation.signs 25 0x5194958491849154815485939583845185ba5398b586869585bab563b398b9a8b6a886a4a941a841a184a964a154a4656594))).map Grid.toRows)
private def box27758_13_gram12_run0 : Option (Grid 12) := box27758_13_gram12_run0Rows.map Grid.ofRows
private theorem box27758_13_gram12_run0_eq : (box27758_13_gram11_left.bind (run row27758Orientation.signs 25 0x5194958491849154815485939583845185ba5398b586869585bab563b398b9a8b6a886a4a941a841a184a964a154a4656594)) = box27758_13_gram12_run0 := by decide +kernel

private theorem box27758_13_gram12_run : box27758_13_gram11_left.bind (run row27758Orientation.signs 25 0x5194958491849154815485939583845185ba5398b586869585bab563b398b9a8b6a886a4a941a841a184a964a154a4656594) = box27758_13_gram12_run0 :=
  box27758_13_gram12_run0_eq

def box27758_13_gram12 : Tree 12 := .close 25 0x5194958491849154815485939583845185ba5398b586869585bab563b398b9a8b6a886a4a941a841a184a964a154a4656594
private theorem box27758_13_gram12_checked : box27758_13_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram12_run (by decide +kernel)

private theorem box27758_13_gram13_run : box27758_13_gram11_right.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram11_right :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram11_right

private def box27758_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram11_right 0 0 1 9 (170760264365659) false).map Grid.toRows)
private def box27758_13_gram13_left : Option (Grid 12) := box27758_13_gram13_leftRows.map Grid.ofRows
private theorem box27758_13_gram13_left_eq : splitChild? row27758Orientation.signs box27758_13_gram11_right 0 0 1 9 (170760264365659) false = box27758_13_gram13_left := by decide +kernel

private def box27758_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram11_right 0 0 1 9 (170760264365659) true).map Grid.toRows)
private def box27758_13_gram13_right : Option (Grid 12) := box27758_13_gram13_rightRows.map Grid.ofRows
private theorem box27758_13_gram13_right_eq : splitChild? row27758Orientation.signs box27758_13_gram11_right 0 0 1 9 (170760264365659) true = box27758_13_gram13_right := by decide +kernel

private def box27758_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram13_left.bind (run row27758Orientation.signs 2 0x43818193))).map Grid.toRows)
private def box27758_13_gram14_run0 : Option (Grid 12) := box27758_13_gram14_run0Rows.map Grid.ofRows
private theorem box27758_13_gram14_run0_eq : (box27758_13_gram13_left.bind (run row27758Orientation.signs 2 0x43818193)) = box27758_13_gram14_run0 := by decide +kernel

private theorem box27758_13_gram14_run : box27758_13_gram13_left.bind (run row27758Orientation.signs 2 0x43818193) = box27758_13_gram14_run0 :=
  box27758_13_gram14_run0_eq

private def box27758_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram14_run0 0 0 4 6 (-142481401950509) false).map Grid.toRows)
private def box27758_13_gram14_left : Option (Grid 12) := box27758_13_gram14_leftRows.map Grid.ofRows
private theorem box27758_13_gram14_left_eq : splitChild? row27758Orientation.signs box27758_13_gram14_run0 0 0 4 6 (-142481401950509) false = box27758_13_gram14_left := by decide +kernel

private def box27758_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram14_run0 0 0 4 6 (-142481401950509) true).map Grid.toRows)
private def box27758_13_gram14_right : Option (Grid 12) := box27758_13_gram14_rightRows.map Grid.ofRows
private theorem box27758_13_gram14_right_eq : splitChild? row27758Orientation.signs box27758_13_gram14_run0 0 0 4 6 (-142481401950509) true = box27758_13_gram14_right := by decide +kernel

private def box27758_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram14_left.bind (run row27758Orientation.signs 2 0xa1646194))).map Grid.toRows)
private def box27758_13_gram15_run0 : Option (Grid 12) := box27758_13_gram15_run0Rows.map Grid.ofRows
private theorem box27758_13_gram15_run0_eq : (box27758_13_gram14_left.bind (run row27758Orientation.signs 2 0xa1646194)) = box27758_13_gram15_run0 := by decide +kernel

private theorem box27758_13_gram15_run : box27758_13_gram14_left.bind (run row27758Orientation.signs 2 0xa1646194) = box27758_13_gram15_run0 :=
  box27758_13_gram15_run0_eq

private def box27758_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram15_run0 0 0 1 9 (151660403630702) false).map Grid.toRows)
private def box27758_13_gram15_left : Option (Grid 12) := box27758_13_gram15_leftRows.map Grid.ofRows
private theorem box27758_13_gram15_left_eq : splitChild? row27758Orientation.signs box27758_13_gram15_run0 0 0 1 9 (151660403630702) false = box27758_13_gram15_left := by decide +kernel

private def box27758_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram15_run0 0 0 1 9 (151660403630702) true).map Grid.toRows)
private def box27758_13_gram15_right : Option (Grid 12) := box27758_13_gram15_rightRows.map Grid.ofRows
private theorem box27758_13_gram15_right_eq : splitChild? row27758Orientation.signs box27758_13_gram15_run0 0 0 1 9 (151660403630702) true = box27758_13_gram15_right := by decide +kernel

private def box27758_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram15_left.bind (run row27758Orientation.signs 12 0x409660946072708187417641403161948193804343919031))).map Grid.toRows)
private def box27758_13_gram16_run0 : Option (Grid 12) := box27758_13_gram16_run0Rows.map Grid.ofRows
private theorem box27758_13_gram16_run0_eq : (box27758_13_gram15_left.bind (run row27758Orientation.signs 12 0x409660946072708187417641403161948193804343919031)) = box27758_13_gram16_run0 := by decide +kernel

private theorem box27758_13_gram16_run : box27758_13_gram15_left.bind (run row27758Orientation.signs 12 0x409660946072708187417641403161948193804343919031) = box27758_13_gram16_run0 :=
  box27758_13_gram16_run0_eq

def box27758_13_gram16 : Tree 12 := .close 12 0x409660946072708187417641403161948193804343919031
private theorem box27758_13_gram16_checked : box27758_13_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram16_run (by decide +kernel)

private def box27758_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram15_right.bind (run row27758Orientation.signs 21 0x8541849085bab5634081b671a841764153418031b1a5a465a16565946194849381934391809195419031))).map Grid.toRows)
private def box27758_13_gram17_run0 : Option (Grid 12) := box27758_13_gram17_run0Rows.map Grid.ofRows
private theorem box27758_13_gram17_run0_eq : (box27758_13_gram15_right.bind (run row27758Orientation.signs 21 0x8541849085bab5634081b671a841764153418031b1a5a465a16565946194849381934391809195419031)) = box27758_13_gram17_run0 := by decide +kernel

private theorem box27758_13_gram17_run : box27758_13_gram15_right.bind (run row27758Orientation.signs 21 0x8541849085bab5634081b671a841764153418031b1a5a465a16565946194849381934391809195419031) = box27758_13_gram17_run0 :=
  box27758_13_gram17_run0_eq

def box27758_13_gram17 : Tree 12 := .close 21 0x8541849085bab5634081b671a841764153418031b1a5a465a16565946194849381934391809195419031
private theorem box27758_13_gram17_checked : box27758_13_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram17_run (by decide +kernel)

def box27758_13_gram15 : Tree 12 := .split 2 0xa1646194 1 9 (151660403630702) box27758_13_gram16 box27758_13_gram17
private theorem box27758_13_gram15_checked : box27758_13_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram15_run box27758_13_gram15_left_eq box27758_13_gram15_right_eq box27758_13_gram16_checked box27758_13_gram17_checked

private theorem box27758_13_gram18_run : box27758_13_gram14_right.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram14_right :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram14_right

private def box27758_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram14_right 0 0 1 9 (151660403630702) false).map Grid.toRows)
private def box27758_13_gram18_left : Option (Grid 12) := box27758_13_gram18_leftRows.map Grid.ofRows
private theorem box27758_13_gram18_left_eq : splitChild? row27758Orientation.signs box27758_13_gram14_right 0 0 1 9 (151660403630702) false = box27758_13_gram18_left := by decide +kernel

private def box27758_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram14_right 0 0 1 9 (151660403630702) true).map Grid.toRows)
private def box27758_13_gram18_right : Option (Grid 12) := box27758_13_gram18_rightRows.map Grid.ofRows
private theorem box27758_13_gram18_right_eq : splitChild? row27758Orientation.signs box27758_13_gram14_right 0 0 1 9 (151660403630702) true = box27758_13_gram18_right := by decide +kernel

private def box27758_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram18_left.bind (run row27758Orientation.signs 25 0x705476207594b584976485937062534140317620609443817081874176418031403161947094819380434391509195419031))).map Grid.toRows)
private def box27758_13_gram19_run0 : Option (Grid 12) := box27758_13_gram19_run0Rows.map Grid.ofRows
private theorem box27758_13_gram19_run0_eq : (box27758_13_gram18_left.bind (run row27758Orientation.signs 25 0x705476207594b584976485937062534140317620609443817081874176418031403161947094819380434391509195419031)) = box27758_13_gram19_run0 := by decide +kernel

private theorem box27758_13_gram19_run : box27758_13_gram18_left.bind (run row27758Orientation.signs 25 0x705476207594b584976485937062534140317620609443817081874176418031403161947094819380434391509195419031) = box27758_13_gram19_run0 :=
  box27758_13_gram19_run0_eq

private def box27758_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram19_run0 0 0 4 6 (-131401637969665) false).map Grid.toRows)
private def box27758_13_gram19_left : Option (Grid 12) := box27758_13_gram19_leftRows.map Grid.ofRows
private theorem box27758_13_gram19_left_eq : splitChild? row27758Orientation.signs box27758_13_gram19_run0 0 0 4 6 (-131401637969665) false = box27758_13_gram19_left := by decide +kernel

private def box27758_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram19_run0 0 0 4 6 (-131401637969665) true).map Grid.toRows)
private def box27758_13_gram19_right : Option (Grid 12) := box27758_13_gram19_rightRows.map Grid.ofRows
private theorem box27758_13_gram19_right_eq : splitChild? row27758Orientation.signs box27758_13_gram19_run0 0 0 4 6 (-131401637969665) true = box27758_13_gram19_right := by decide +kernel

private def box27758_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram19_left.bind (run row27758Orientation.signs 4 0x7610607270627641))).map Grid.toRows)
private def box27758_13_gram20_run0 : Option (Grid 12) := box27758_13_gram20_run0Rows.map Grid.ofRows
private theorem box27758_13_gram20_run0_eq : (box27758_13_gram19_left.bind (run row27758Orientation.signs 4 0x7610607270627641)) = box27758_13_gram20_run0 := by decide +kernel

private theorem box27758_13_gram20_run : box27758_13_gram19_left.bind (run row27758Orientation.signs 4 0x7610607270627641) = box27758_13_gram20_run0 :=
  box27758_13_gram20_run0_eq

def box27758_13_gram20 : Tree 12 := .close 4 0x7610607270627641
private theorem box27758_13_gram20_checked : box27758_13_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram20_run (by decide +kernel)

private def box27758_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram19_right.bind (run row27758Orientation.signs 26 0x53105398509885b7b563b671807187417590719097108710b1a5a1656574a1647062974176417541762065947194619460949764))).map Grid.toRows)
private def box27758_13_gram21_run0 : Option (Grid 12) := box27758_13_gram21_run0Rows.map Grid.ofRows
private theorem box27758_13_gram21_run0_eq : (box27758_13_gram19_right.bind (run row27758Orientation.signs 26 0x53105398509885b7b563b671807187417590719097108710b1a5a1656574a1647062974176417541762065947194619460949764)) = box27758_13_gram21_run0 := by decide +kernel

private theorem box27758_13_gram21_run : box27758_13_gram19_right.bind (run row27758Orientation.signs 26 0x53105398509885b7b563b671807187417590719097108710b1a5a1656574a1647062974176417541762065947194619460949764) = box27758_13_gram21_run0 :=
  box27758_13_gram21_run0_eq

def box27758_13_gram21 : Tree 12 := .close 26 0x53105398509885b7b563b671807187417590719097108710b1a5a1656574a1647062974176417541762065947194619460949764
private theorem box27758_13_gram21_checked : box27758_13_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram21_run (by decide +kernel)

def box27758_13_gram19 : Tree 12 := .split 25 0x705476207594b584976485937062534140317620609443817081874176418031403161947094819380434391509195419031 4 6 (-131401637969665) box27758_13_gram20 box27758_13_gram21
private theorem box27758_13_gram19_checked : box27758_13_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram19_run box27758_13_gram19_left_eq box27758_13_gram19_right_eq box27758_13_gram20_checked box27758_13_gram21_checked

private def box27758_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram18_right.bind (run row27758Orientation.signs 25 0x82534081526052618541504184902160609440818490b0727081408187415341803165946194819343918091509195419031))).map Grid.toRows)
private def box27758_13_gram22_run0 : Option (Grid 12) := box27758_13_gram22_run0Rows.map Grid.ofRows
private theorem box27758_13_gram22_run0_eq : (box27758_13_gram18_right.bind (run row27758Orientation.signs 25 0x82534081526052618541504184902160609440818490b0727081408187415341803165946194819343918091509195419031)) = box27758_13_gram22_run0 := by decide +kernel

private theorem box27758_13_gram22_run : box27758_13_gram18_right.bind (run row27758Orientation.signs 25 0x82534081526052618541504184902160609440818490b0727081408187415341803165946194819343918091509195419031) = box27758_13_gram22_run0 :=
  box27758_13_gram22_run0_eq

private def box27758_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram22_run0 0 0 4 6 (-131401637969665) false).map Grid.toRows)
private def box27758_13_gram22_left : Option (Grid 12) := box27758_13_gram22_leftRows.map Grid.ofRows
private theorem box27758_13_gram22_left_eq : splitChild? row27758Orientation.signs box27758_13_gram22_run0 0 0 4 6 (-131401637969665) false = box27758_13_gram22_left := by decide +kernel

private def box27758_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram22_run0 0 0 4 6 (-131401637969665) true).map Grid.toRows)
private def box27758_13_gram22_right : Option (Grid 12) := box27758_13_gram22_rightRows.map Grid.ofRows
private theorem box27758_13_gram22_right_eq : splitChild? row27758Orientation.signs box27758_13_gram22_run0 0 0 4 6 (-131401637969665) true = box27758_13_gram22_right := by decide +kernel

private def box27758_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram22_left.bind (run row27758Orientation.signs 14 0x85bab563b671a84176416541b398b1a5a465a1656194b984b584a164))).map Grid.toRows)
private def box27758_13_gram23_run0 : Option (Grid 12) := box27758_13_gram23_run0Rows.map Grid.ofRows
private theorem box27758_13_gram23_run0_eq : (box27758_13_gram22_left.bind (run row27758Orientation.signs 14 0x85bab563b671a84176416541b398b1a5a465a1656194b984b584a164)) = box27758_13_gram23_run0 := by decide +kernel

private theorem box27758_13_gram23_run : box27758_13_gram22_left.bind (run row27758Orientation.signs 14 0x85bab563b671a84176416541b398b1a5a465a1656194b984b584a164) = box27758_13_gram23_run0 :=
  box27758_13_gram23_run0_eq

def box27758_13_gram23 : Tree 12 := .close 14 0x85bab563b671a84176416541b398b1a5a465a1656194b984b584a164
private theorem box27758_13_gram23_checked : box27758_13_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram23_run (by decide +kernel)

private def box27758_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram22_right.bind (run row27758Orientation.signs 18 0x85bab574a841b48075949764a164b083a461764176212180b398a1656194b98482618641))).map Grid.toRows)
private def box27758_13_gram24_run0 : Option (Grid 12) := box27758_13_gram24_run0Rows.map Grid.ofRows
private theorem box27758_13_gram24_run0_eq : (box27758_13_gram22_right.bind (run row27758Orientation.signs 18 0x85bab574a841b48075949764a164b083a461764176212180b398a1656194b98482618641)) = box27758_13_gram24_run0 := by decide +kernel

private theorem box27758_13_gram24_run : box27758_13_gram22_right.bind (run row27758Orientation.signs 18 0x85bab574a841b48075949764a164b083a461764176212180b398a1656194b98482618641) = box27758_13_gram24_run0 :=
  box27758_13_gram24_run0_eq

def box27758_13_gram24 : Tree 12 := .close 18 0x85bab574a841b48075949764a164b083a461764176212180b398a1656194b98482618641
private theorem box27758_13_gram24_checked : box27758_13_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram24_run (by decide +kernel)

def box27758_13_gram22 : Tree 12 := .split 25 0x82534081526052618541504184902160609440818490b0727081408187415341803165946194819343918091509195419031 4 6 (-131401637969665) box27758_13_gram23 box27758_13_gram24
private theorem box27758_13_gram22_checked : box27758_13_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram22_run box27758_13_gram22_left_eq box27758_13_gram22_right_eq box27758_13_gram23_checked box27758_13_gram24_checked

def box27758_13_gram18 : Tree 12 := .split 0 0x0 1 9 (151660403630702) box27758_13_gram19 box27758_13_gram22
private theorem box27758_13_gram18_checked : box27758_13_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram18_run box27758_13_gram18_left_eq box27758_13_gram18_right_eq box27758_13_gram19_checked box27758_13_gram22_checked

def box27758_13_gram14 : Tree 12 := .split 2 0x43818193 4 6 (-142481401950509) box27758_13_gram15 box27758_13_gram18
private theorem box27758_13_gram14_checked : box27758_13_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram14_run box27758_13_gram14_left_eq box27758_13_gram14_right_eq box27758_13_gram15_checked box27758_13_gram18_checked

private def box27758_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram13_right.bind (run row27758Orientation.signs 6 0x849040818031819380919541))).map Grid.toRows)
private def box27758_13_gram25_run0 : Option (Grid 12) := box27758_13_gram25_run0Rows.map Grid.ofRows
private theorem box27758_13_gram25_run0_eq : (box27758_13_gram13_right.bind (run row27758Orientation.signs 6 0x849040818031819380919541)) = box27758_13_gram25_run0 := by decide +kernel

private theorem box27758_13_gram25_run : box27758_13_gram13_right.bind (run row27758Orientation.signs 6 0x849040818031819380919541) = box27758_13_gram25_run0 :=
  box27758_13_gram25_run0_eq

private def box27758_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram25_run0 0 0 4 6 (-142481401950509) false).map Grid.toRows)
private def box27758_13_gram25_left : Option (Grid 12) := box27758_13_gram25_leftRows.map Grid.ofRows
private theorem box27758_13_gram25_left_eq : splitChild? row27758Orientation.signs box27758_13_gram25_run0 0 0 4 6 (-142481401950509) false = box27758_13_gram25_left := by decide +kernel

private def box27758_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram25_run0 0 0 4 6 (-142481401950509) true).map Grid.toRows)
private def box27758_13_gram25_right : Option (Grid 12) := box27758_13_gram25_rightRows.map Grid.ofRows
private theorem box27758_13_gram25_right_eq : splitChild? row27758Orientation.signs box27758_13_gram25_run0 0 0 4 6 (-142481401950509) true = box27758_13_gram25_right := by decide +kernel

private def box27758_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram25_left.bind (run row27758Orientation.signs 4 0xa184a46576946594))).map Grid.toRows)
private def box27758_13_gram26_run0 : Option (Grid 12) := box27758_13_gram26_run0Rows.map Grid.ofRows
private theorem box27758_13_gram26_run0_eq : (box27758_13_gram25_left.bind (run row27758Orientation.signs 4 0xa184a46576946594)) = box27758_13_gram26_run0 := by decide +kernel

private theorem box27758_13_gram26_run : box27758_13_gram25_left.bind (run row27758Orientation.signs 4 0xa184a46576946594) = box27758_13_gram26_run0 :=
  box27758_13_gram26_run0_eq

private def box27758_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram26_run0 0 0 1 9 (189860125100616) false).map Grid.toRows)
private def box27758_13_gram26_left : Option (Grid 12) := box27758_13_gram26_leftRows.map Grid.ofRows
private theorem box27758_13_gram26_left_eq : splitChild? row27758Orientation.signs box27758_13_gram26_run0 0 0 1 9 (189860125100616) false = box27758_13_gram26_left := by decide +kernel

private def box27758_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram26_run0 0 0 1 9 (189860125100616) true).map Grid.toRows)
private def box27758_13_gram26_right : Option (Grid 12) := box27758_13_gram26_rightRows.map Grid.ofRows
private theorem box27758_13_gram26_right_eq : splitChild? row27758Orientation.signs box27758_13_gram26_run0 0 0 1 9 (189860125100616) true = box27758_13_gram26_right := by decide +kernel

private def box27758_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram26_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a451a84185baa184a154b563b671a451854153416120b398b1a5b1a46094b984a184b56343814081b671a45153418490b480b398b984b184a184b083b072438170814081a841874180318490b1a5a465a1656594619481938093439195419031))).map Grid.toRows)
private def box27758_13_gram27_run0 : Option (Grid 12) := box27758_13_gram27_run0Rows.map Grid.ofRows
private theorem box27758_13_gram27_run0_eq : (box27758_13_gram26_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a451a84185baa184a154b563b671a451854153416120b398b1a5b1a46094b984a184b56343814081b671a45153418490b480b398b984b184a184b083b072438170814081a841874180318490b1a5a465a1656594619481938093439195419031)) = box27758_13_gram27_run0 := by decide +kernel

private def box27758_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram27_run0.bind (run row27758Orientation.signs 19 0x41a5a185a184a451a84185baa184a154b563b671a451854153416120b398b1a5b1a46094b984))).map Grid.toRows)
private def box27758_13_gram27_run32 : Option (Grid 12) := box27758_13_gram27_run32Rows.map Grid.ofRows
private theorem box27758_13_gram27_run32_eq : (box27758_13_gram27_run0.bind (run row27758Orientation.signs 19 0x41a5a185a184a451a84185baa184a154b563b671a451854153416120b398b1a5b1a46094b984)) = box27758_13_gram27_run32 := by decide +kernel

private theorem box27758_13_gram27_run : box27758_13_gram26_left.bind (run row27758Orientation.signs 51 0x41a5a185a184a451a84185baa184a154b563b671a451854153416120b398b1a5b1a46094b984a184b56343814081b671a45153418490b480b398b984b184a184b083b072438170814081a841874180318490b1a5a465a1656594619481938093439195419031) = box27758_13_gram27_run32 :=
  run_from_eq row27758Orientation.signs 32 19 0x41a5a185a184a451a84185baa184a154b563b671a451854153416120b398b1a5b1a46094b984a184b56343814081b671a45153418490b480b398b984b184a184b083b072438170814081a841874180318490b1a5a465a1656594619481938093439195419031 box27758_13_gram27_run0_eq (box27758_13_gram27_run32_eq)

def box27758_13_gram27 : Tree 12 := .close 51 0x41a5a185a184a451a84185baa184a154b563b671a451854153416120b398b1a5b1a46094b984a184b56343814081b671a45153418490b480b398b984b184a184b083b072438170814081a841874180318490b1a5a465a1656594619481938093439195419031
private theorem box27758_13_gram27_checked : box27758_13_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram27_run (by decide +kernel)

private def box27758_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram26_right.bind (run row27758Orientation.signs 32 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b4a8b398b1a5b1a4b984a1845341b480a485b083b07243818541704184906120b4a8b3986094b9844081a841803176218490a465a1656594619481938093439195419031))).map Grid.toRows)
private def box27758_13_gram28_run0 : Option (Grid 12) := box27758_13_gram28_run0Rows.map Grid.ofRows
private theorem box27758_13_gram28_run0_eq : (box27758_13_gram26_right.bind (run row27758Orientation.signs 32 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b4a8b398b1a5b1a4b984a1845341b480a485b083b07243818541704184906120b4a8b3986094b9844081a841803176218490a465a1656594619481938093439195419031)) = box27758_13_gram28_run0 := by decide +kernel

private def box27758_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram28_run0.bind (run row27758Orientation.signs 32 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b4a8b398))).map Grid.toRows)
private def box27758_13_gram28_run32 : Option (Grid 12) := box27758_13_gram28_run32Rows.map Grid.ofRows
private theorem box27758_13_gram28_run32_eq : (box27758_13_gram28_run0.bind (run row27758Orientation.signs 32 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b4a8b398)) = box27758_13_gram28_run32 := by decide +kernel

private def box27758_13_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram28_run32.bind (run row27758Orientation.signs 32 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398))).map Grid.toRows)
private def box27758_13_gram28_run64 : Option (Grid 12) := box27758_13_gram28_run64Rows.map Grid.ofRows
private theorem box27758_13_gram28_run64_eq : (box27758_13_gram28_run32.bind (run row27758Orientation.signs 32 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398)) = box27758_13_gram28_run64 := by decide +kernel

private def box27758_13_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram28_run64.bind (run row27758Orientation.signs 28 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984))).map Grid.toRows)
private def box27758_13_gram28_run96 : Option (Grid 12) := box27758_13_gram28_run96Rows.map Grid.ofRows
private theorem box27758_13_gram28_run96_eq : (box27758_13_gram28_run64.bind (run row27758Orientation.signs 28 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984)) = box27758_13_gram28_run96 := by decide +kernel

private theorem box27758_13_gram28_run : box27758_13_gram26_right.bind (run row27758Orientation.signs 124 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b4a8b398b1a5b1a4b984a1845341b480a485b083b07243818541704184906120b4a8b3986094b9844081a841803176218490a465a1656594619481938093439195419031) = box27758_13_gram28_run96 :=
  run_from_eq row27758Orientation.signs 32 92 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b4a8b398b1a5b1a4b984a1845341b480a485b083b07243818541704184906120b4a8b3986094b9844081a841803176218490a465a1656594619481938093439195419031 box27758_13_gram28_run0_eq (run_from_eq row27758Orientation.signs 32 60 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b4a8b398 box27758_13_gram28_run32_eq (run_from_eq row27758Orientation.signs 32 28 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398 box27758_13_gram28_run64_eq (box27758_13_gram28_run96_eq)))

private def box27758_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram28_run96 0 0 4 6 (-153561165931353) false).map Grid.toRows)
private def box27758_13_gram28_left : Option (Grid 12) := box27758_13_gram28_leftRows.map Grid.ofRows
private theorem box27758_13_gram28_left_eq : splitChild? row27758Orientation.signs box27758_13_gram28_run96 0 0 4 6 (-153561165931353) false = box27758_13_gram28_left := by decide +kernel

private def box27758_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram28_run96 0 0 4 6 (-153561165931353) true).map Grid.toRows)
private def box27758_13_gram28_right : Option (Grid 12) := box27758_13_gram28_rightRows.map Grid.ofRows
private theorem box27758_13_gram28_right_eq : splitChild? row27758Orientation.signs box27758_13_gram28_run96 0 0 4 6 (-153561165931353) true = box27758_13_gram28_right := by decide +kernel

private def box27758_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram28_left.bind (run row27758Orientation.signs 10 0x85bab563b6716120b398b1a4769465946094b984))).map Grid.toRows)
private def box27758_13_gram29_run0 : Option (Grid 12) := box27758_13_gram29_run0Rows.map Grid.ofRows
private theorem box27758_13_gram29_run0_eq : (box27758_13_gram28_left.bind (run row27758Orientation.signs 10 0x85bab563b6716120b398b1a4769465946094b984)) = box27758_13_gram29_run0 := by decide +kernel

private theorem box27758_13_gram29_run : box27758_13_gram28_left.bind (run row27758Orientation.signs 10 0x85bab563b6716120b398b1a4769465946094b984) = box27758_13_gram29_run0 :=
  box27758_13_gram29_run0_eq

def box27758_13_gram29 : Tree 12 := .close 10 0x85bab563b6716120b398b1a4769465946094b984
private theorem box27758_13_gram29_checked : box27758_13_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram29_run (by decide +kernel)

private def box27758_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram28_right.bind (run row27758Orientation.signs 32 0x85bab593b9835381b36185bab398b1a5a184b983b5635381b671b36185bab398b1a5a485b1a4a184b983b563b671b361a8417621612085bab4a8b398b1a5a485a165b1a4659461946094b984a184b563b671b480))).map Grid.toRows)
private def box27758_13_gram30_run0 : Option (Grid 12) := box27758_13_gram30_run0Rows.map Grid.ofRows
private theorem box27758_13_gram30_run0_eq : (box27758_13_gram28_right.bind (run row27758Orientation.signs 32 0x85bab593b9835381b36185bab398b1a5a184b983b5635381b671b36185bab398b1a5a485b1a4a184b983b563b671b361a8417621612085bab4a8b398b1a5a485a165b1a4659461946094b984a184b563b671b480)) = box27758_13_gram30_run0 := by decide +kernel

private def box27758_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram30_run0.bind (run row27758Orientation.signs 10 0x85bab593b9835381b36185bab398b1a5a184b983))).map Grid.toRows)
private def box27758_13_gram30_run32 : Option (Grid 12) := box27758_13_gram30_run32Rows.map Grid.ofRows
private theorem box27758_13_gram30_run32_eq : (box27758_13_gram30_run0.bind (run row27758Orientation.signs 10 0x85bab593b9835381b36185bab398b1a5a184b983)) = box27758_13_gram30_run32 := by decide +kernel

private theorem box27758_13_gram30_run : box27758_13_gram28_right.bind (run row27758Orientation.signs 42 0x85bab593b9835381b36185bab398b1a5a184b983b5635381b671b36185bab398b1a5a485b1a4a184b983b563b671b361a8417621612085bab4a8b398b1a5a485a165b1a4659461946094b984a184b563b671b480) = box27758_13_gram30_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x85bab593b9835381b36185bab398b1a5a184b983b5635381b671b36185bab398b1a5a485b1a4a184b983b563b671b361a8417621612085bab4a8b398b1a5a485a165b1a4659461946094b984a184b563b671b480 box27758_13_gram30_run0_eq (box27758_13_gram30_run32_eq)

def box27758_13_gram30 : Tree 12 := .close 42 0x85bab593b9835381b36185bab398b1a5a184b983b5635381b671b36185bab398b1a5a485b1a4a184b983b563b671b361a8417621612085bab4a8b398b1a5a485a165b1a4659461946094b984a184b563b671b480
private theorem box27758_13_gram30_checked : box27758_13_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram30_run (by decide +kernel)

def box27758_13_gram28 : Tree 12 := .split 124 0x85bab4a8b398b1a5a485b1a4b984a184b083b563b67185bab4a8b398b1a5a485b1a4b984a184b563b67185bab4a8b398b1a5a485b1a4b984a184b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671b48085bab4a8b398b1a5a485b1a4b984a184b083b563b671a451b48085bab4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b480b4a8b398b1a5b1a4b984a184b083b563b671a451b4a8b398b1a5b1a4b984a1845341b480a485b083b07243818541704184906120b4a8b3986094b9844081a841803176218490a465a1656594619481938093439195419031 4 6 (-153561165931353) box27758_13_gram29 box27758_13_gram30
private theorem box27758_13_gram28_checked : box27758_13_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram28_run box27758_13_gram28_left_eq box27758_13_gram28_right_eq box27758_13_gram29_checked box27758_13_gram30_checked

def box27758_13_gram26 : Tree 12 := .split 4 0xa184a46576946594 1 9 (189860125100616) box27758_13_gram27 box27758_13_gram28
private theorem box27758_13_gram26_checked : box27758_13_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram26_run box27758_13_gram26_left_eq box27758_13_gram26_right_eq box27758_13_gram27_checked box27758_13_gram28_checked

private theorem box27758_13_gram31_run : box27758_13_gram25_right.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram25_right :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram25_right

private def box27758_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram25_right 0 0 1 9 (189860125100616) false).map Grid.toRows)
private def box27758_13_gram31_left : Option (Grid 12) := box27758_13_gram31_leftRows.map Grid.ofRows
private theorem box27758_13_gram31_left_eq : splitChild? row27758Orientation.signs box27758_13_gram25_right 0 0 1 9 (189860125100616) false = box27758_13_gram31_left := by decide +kernel

private def box27758_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram25_right 0 0 1 9 (189860125100616) true).map Grid.toRows)
private def box27758_13_gram31_right : Option (Grid 12) := box27758_13_gram31_rightRows.map Grid.ofRows
private theorem box27758_13_gram31_right_eq : splitChild? row27758Orientation.signs box27758_13_gram25_right 0 0 1 9 (189860125100616) true = box27758_13_gram31_right := by decide +kernel

private def box27758_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram31_left.bind (run row27758Orientation.signs 15 0x53418490438140818490b072708140818741803182648193864343919031))).map Grid.toRows)
private def box27758_13_gram32_run0 : Option (Grid 12) := box27758_13_gram32_run0Rows.map Grid.ofRows
private theorem box27758_13_gram32_run0_eq : (box27758_13_gram31_left.bind (run row27758Orientation.signs 15 0x53418490438140818490b072708140818741803182648193864343919031)) = box27758_13_gram32_run0 := by decide +kernel

private theorem box27758_13_gram32_run : box27758_13_gram31_left.bind (run row27758Orientation.signs 15 0x53418490438140818490b072708140818741803182648193864343919031) = box27758_13_gram32_run0 :=
  box27758_13_gram32_run0_eq

private def box27758_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram32_run0 0 0 4 6 (-131401637969665) false).map Grid.toRows)
private def box27758_13_gram32_left : Option (Grid 12) := box27758_13_gram32_leftRows.map Grid.ofRows
private theorem box27758_13_gram32_left_eq : splitChild? row27758Orientation.signs box27758_13_gram32_run0 0 0 4 6 (-131401637969665) false = box27758_13_gram32_left := by decide +kernel

private def box27758_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram32_run0 0 0 4 6 (-131401637969665) true).map Grid.toRows)
private def box27758_13_gram32_right : Option (Grid 12) := box27758_13_gram32_rightRows.map Grid.ofRows
private theorem box27758_13_gram32_right_eq : splitChild? row27758Orientation.signs box27758_13_gram32_run0 0 0 4 6 (-131401637969665) true = box27758_13_gram32_right := by decide +kernel

private def box27758_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram32_left.bind (run row27758Orientation.signs 32 0x908480545081845185ba5084b563b671a84176212180b1a5a1847164b563b67182718261a45176212180a165a184b164a4618261a841864165412160b3988296b1a5a465a165659461946094b98492644281b480))).map Grid.toRows)
private def box27758_13_gram33_run0 : Option (Grid 12) := box27758_13_gram33_run0Rows.map Grid.ofRows
private theorem box27758_13_gram33_run0_eq : (box27758_13_gram32_left.bind (run row27758Orientation.signs 32 0x908480545081845185ba5084b563b671a84176212180b1a5a1847164b563b67182718261a45176212180a165a184b164a4618261a841864165412160b3988296b1a5a465a165659461946094b98492644281b480)) = box27758_13_gram33_run0 := by decide +kernel

private def box27758_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram33_run0.bind (run row27758Orientation.signs 10 0x908480545081845185ba5084b563b671a8417621))).map Grid.toRows)
private def box27758_13_gram33_run32 : Option (Grid 12) := box27758_13_gram33_run32Rows.map Grid.ofRows
private theorem box27758_13_gram33_run32_eq : (box27758_13_gram33_run0.bind (run row27758Orientation.signs 10 0x908480545081845185ba5084b563b671a8417621)) = box27758_13_gram33_run32 := by decide +kernel

private theorem box27758_13_gram33_run : box27758_13_gram32_left.bind (run row27758Orientation.signs 42 0x908480545081845185ba5084b563b671a84176212180b1a5a1847164b563b67182718261a45176212180a165a184b164a4618261a841864165412160b3988296b1a5a465a165659461946094b98492644281b480) = box27758_13_gram33_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x908480545081845185ba5084b563b671a84176212180b1a5a1847164b563b67182718261a45176212180a165a184b164a4618261a841864165412160b3988296b1a5a465a165659461946094b98492644281b480 box27758_13_gram33_run0_eq (box27758_13_gram33_run32_eq)

def box27758_13_gram33 : Tree 12 := .close 42 0x908480545081845185ba5084b563b671a84176212180b1a5a1847164b563b67182718261a45176212180a165a184b164a4618261a841864165412160b3988296b1a5a465a165659461946094b98492644281b480
private theorem box27758_13_gram33_checked : box27758_13_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram33_run (by decide +kernel)

private def box27758_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram32_right.bind (run row27758Orientation.signs 15 0x759497648231762121803210826121808261823132612160864061946094))).map Grid.toRows)
private def box27758_13_gram34_run0 : Option (Grid 12) := box27758_13_gram34_run0Rows.map Grid.ofRows
private theorem box27758_13_gram34_run0_eq : (box27758_13_gram32_right.bind (run row27758Orientation.signs 15 0x759497648231762121803210826121808261823132612160864061946094)) = box27758_13_gram34_run0 := by decide +kernel

private theorem box27758_13_gram34_run : box27758_13_gram32_right.bind (run row27758Orientation.signs 15 0x759497648231762121803210826121808261823132612160864061946094) = box27758_13_gram34_run0 :=
  box27758_13_gram34_run0_eq

private def box27758_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram34_run0 0 0 1 9 (180310194733137) false).map Grid.toRows)
private def box27758_13_gram34_left : Option (Grid 12) := box27758_13_gram34_leftRows.map Grid.ofRows
private theorem box27758_13_gram34_left_eq : splitChild? row27758Orientation.signs box27758_13_gram34_run0 0 0 1 9 (180310194733137) false = box27758_13_gram34_left := by decide +kernel

private def box27758_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram34_run0 0 0 1 9 (180310194733137) true).map Grid.toRows)
private def box27758_13_gram34_right : Option (Grid 12) := box27758_13_gram34_rightRows.map Grid.ofRows
private theorem box27758_13_gram34_right_eq : splitChild? row27758Orientation.signs box27758_13_gram34_run0 0 0 1 9 (180310194733137) true = box27758_13_gram34_right := by decide +kernel

private def box27758_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram34_left.bind (run row27758Orientation.signs 32 0x85bab532a86152613261a841864185415341849021803210b398b287a465a16565946194b98452748764819380934391428182619541823190317621b48021803210))).map Grid.toRows)
private def box27758_13_gram35_run0 : Option (Grid 12) := box27758_13_gram35_run0Rows.map Grid.ofRows
private theorem box27758_13_gram35_run0_eq : (box27758_13_gram34_left.bind (run row27758Orientation.signs 32 0x85bab532a86152613261a841864185415341849021803210b398b287a465a16565946194b98452748764819380934391428182619541823190317621b48021803210)) = box27758_13_gram35_run0 := by decide +kernel

private def box27758_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram35_run0.bind (run row27758Orientation.signs 1 0x85ba))).map Grid.toRows)
private def box27758_13_gram35_run32 : Option (Grid 12) := box27758_13_gram35_run32Rows.map Grid.ofRows
private theorem box27758_13_gram35_run32_eq : (box27758_13_gram35_run0.bind (run row27758Orientation.signs 1 0x85ba)) = box27758_13_gram35_run32 := by decide +kernel

private theorem box27758_13_gram35_run : box27758_13_gram34_left.bind (run row27758Orientation.signs 33 0x85bab532a86152613261a841864185415341849021803210b398b287a465a16565946194b98452748764819380934391428182619541823190317621b48021803210) = box27758_13_gram35_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x85bab532a86152613261a841864185415341849021803210b398b287a465a16565946194b98452748764819380934391428182619541823190317621b48021803210 box27758_13_gram35_run0_eq (box27758_13_gram35_run32_eq)

def box27758_13_gram35 : Tree 12 := .close 33 0x85bab532a86152613261a841864185415341849021803210b398b287a465a16565946194b98452748764819380934391428182619541823190317621b48021803210
private theorem box27758_13_gram35_checked : box27758_13_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram35_run (by decide +kernel)

private def box27758_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram34_right.bind (run row27758Orientation.signs 21 0x85bab563b671a861a8418641854153417621b398b1a5a465a16563946194b984b1847164819365434391))).map Grid.toRows)
private def box27758_13_gram36_run0 : Option (Grid 12) := box27758_13_gram36_run0Rows.map Grid.ofRows
private theorem box27758_13_gram36_run0_eq : (box27758_13_gram34_right.bind (run row27758Orientation.signs 21 0x85bab563b671a861a8418641854153417621b398b1a5a465a16563946194b984b1847164819365434391)) = box27758_13_gram36_run0 := by decide +kernel

private theorem box27758_13_gram36_run : box27758_13_gram34_right.bind (run row27758Orientation.signs 21 0x85bab563b671a861a8418641854153417621b398b1a5a465a16563946194b984b1847164819365434391) = box27758_13_gram36_run0 :=
  box27758_13_gram36_run0_eq

def box27758_13_gram36 : Tree 12 := .close 21 0x85bab563b671a861a8418641854153417621b398b1a5a465a16563946194b984b1847164819365434391
private theorem box27758_13_gram36_checked : box27758_13_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram36_run (by decide +kernel)

def box27758_13_gram34 : Tree 12 := .split 15 0x759497648231762121803210826121808261823132612160864061946094 1 9 (180310194733137) box27758_13_gram35 box27758_13_gram36
private theorem box27758_13_gram34_checked : box27758_13_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram34_run box27758_13_gram34_left_eq box27758_13_gram34_right_eq box27758_13_gram35_checked box27758_13_gram36_checked

def box27758_13_gram32 : Tree 12 := .split 15 0x53418490438140818490b072708140818741803182648193864343919031 4 6 (-131401637969665) box27758_13_gram33 box27758_13_gram34
private theorem box27758_13_gram32_checked : box27758_13_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram32_run box27758_13_gram32_left_eq box27758_13_gram32_right_eq box27758_13_gram33_checked box27758_13_gram34_checked

private def box27758_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram31_right.bind (run row27758Orientation.signs 19 0xb083854153418490609443814281408182718261864180318490619481938093439195419031))).map Grid.toRows)
private def box27758_13_gram37_run0 : Option (Grid 12) := box27758_13_gram37_run0Rows.map Grid.ofRows
private theorem box27758_13_gram37_run0_eq : (box27758_13_gram31_right.bind (run row27758Orientation.signs 19 0xb083854153418490609443814281408182718261864180318490619481938093439195419031)) = box27758_13_gram37_run0 := by decide +kernel

private theorem box27758_13_gram37_run : box27758_13_gram31_right.bind (run row27758Orientation.signs 19 0xb083854153418490609443814281408182718261864180318490619481938093439195419031) = box27758_13_gram37_run0 :=
  box27758_13_gram37_run0_eq

private def box27758_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram37_run0 0 0 4 6 (-131401637969665) false).map Grid.toRows)
private def box27758_13_gram37_left : Option (Grid 12) := box27758_13_gram37_leftRows.map Grid.ofRows
private theorem box27758_13_gram37_left_eq : splitChild? row27758Orientation.signs box27758_13_gram37_run0 0 0 4 6 (-131401637969665) false = box27758_13_gram37_left := by decide +kernel

private def box27758_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram37_run0 0 0 4 6 (-131401637969665) true).map Grid.toRows)
private def box27758_13_gram37_right : Option (Grid 12) := box27758_13_gram37_rightRows.map Grid.ofRows
private theorem box27758_13_gram37_right_eq : splitChild? row27758Orientation.signs box27758_13_gram37_run0 0 0 4 6 (-131401637969665) true = box27758_13_gram37_right := by decide +kernel

private def box27758_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram37_left.bind (run row27758Orientation.signs 32 0x85bab593b980b398b083b0828231b98021803210b398b287b9848764b083b082826182317621b48021803210b398b287b984b08282618231b480218032108261a8418231218082303210a18482612180a465a165659461948264326442608640))).map Grid.toRows)
private def box27758_13_gram38_run0 : Option (Grid 12) := box27758_13_gram38_run0Rows.map Grid.ofRows
private theorem box27758_13_gram38_run0_eq : (box27758_13_gram37_left.bind (run row27758Orientation.signs 32 0x85bab593b980b398b083b0828231b98021803210b398b287b9848764b083b082826182317621b48021803210b398b287b984b08282618231b480218032108261a8418231218082303210a18482612180a465a165659461948264326442608640)) = box27758_13_gram38_run0 := by decide +kernel

private def box27758_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram38_run0.bind (run row27758Orientation.signs 16 0x85bab593b980b398b083b0828231b98021803210b398b287b9848764b083b082))).map Grid.toRows)
private def box27758_13_gram38_run32 : Option (Grid 12) := box27758_13_gram38_run32Rows.map Grid.ofRows
private theorem box27758_13_gram38_run32_eq : (box27758_13_gram38_run0.bind (run row27758Orientation.signs 16 0x85bab593b980b398b083b0828231b98021803210b398b287b9848764b083b082)) = box27758_13_gram38_run32 := by decide +kernel

private theorem box27758_13_gram38_run : box27758_13_gram37_left.bind (run row27758Orientation.signs 48 0x85bab593b980b398b083b0828231b98021803210b398b287b9848764b083b082826182317621b48021803210b398b287b984b08282618231b480218032108261a8418231218082303210a18482612180a465a165659461948264326442608640) = box27758_13_gram38_run32 :=
  run_from_eq row27758Orientation.signs 32 16 0x85bab593b980b398b083b0828231b98021803210b398b287b9848764b083b082826182317621b48021803210b398b287b984b08282618231b480218032108261a8418231218082303210a18482612180a465a165659461948264326442608640 box27758_13_gram38_run0_eq (box27758_13_gram38_run32_eq)

def box27758_13_gram38 : Tree 12 := .close 48 0x85bab593b980b398b083b0828231b98021803210b398b287b9848764b083b082826182317621b48021803210b398b287b984b08282618231b480218032108261a8418231218082303210a18482612180a465a165659461948264326442608640
private theorem box27758_13_gram38_checked : box27758_13_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram38_run (by decide +kernel)

private def box27758_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram37_right.bind (run row27758Orientation.signs 32 0x8154845185bab593a821b9802180b398b083b082a26182618231b98021803210b398b287b984b083b08282618231b48021803210b398b984b083b08282618231b48021803210b398b287b9848764b08282618231762121803210826186412180a1656594619482644281826186414260))).map Grid.toRows)
private def box27758_13_gram39_run0 : Option (Grid 12) := box27758_13_gram39_run0Rows.map Grid.ofRows
private theorem box27758_13_gram39_run0_eq : (box27758_13_gram37_right.bind (run row27758Orientation.signs 32 0x8154845185bab593a821b9802180b398b083b082a26182618231b98021803210b398b287b984b083b08282618231b48021803210b398b984b083b08282618231b48021803210b398b287b9848764b08282618231762121803210826186412180a1656594619482644281826186414260)) = box27758_13_gram39_run0 := by decide +kernel

private def box27758_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram39_run0.bind (run row27758Orientation.signs 24 0x8154845185bab593a821b9802180b398b083b082a26182618231b98021803210b398b287b984b083b08282618231b480))).map Grid.toRows)
private def box27758_13_gram39_run32 : Option (Grid 12) := box27758_13_gram39_run32Rows.map Grid.ofRows
private theorem box27758_13_gram39_run32_eq : (box27758_13_gram39_run0.bind (run row27758Orientation.signs 24 0x8154845185bab593a821b9802180b398b083b082a26182618231b98021803210b398b287b984b083b08282618231b480)) = box27758_13_gram39_run32 := by decide +kernel

private theorem box27758_13_gram39_run : box27758_13_gram37_right.bind (run row27758Orientation.signs 56 0x8154845185bab593a821b9802180b398b083b082a26182618231b98021803210b398b287b984b083b08282618231b48021803210b398b984b083b08282618231b48021803210b398b287b9848764b08282618231762121803210826186412180a1656594619482644281826186414260) = box27758_13_gram39_run32 :=
  run_from_eq row27758Orientation.signs 32 24 0x8154845185bab593a821b9802180b398b083b082a26182618231b98021803210b398b287b984b083b08282618231b48021803210b398b984b083b08282618231b48021803210b398b287b9848764b08282618231762121803210826186412180a1656594619482644281826186414260 box27758_13_gram39_run0_eq (box27758_13_gram39_run32_eq)

def box27758_13_gram39 : Tree 12 := .close 56 0x8154845185bab593a821b9802180b398b083b082a26182618231b98021803210b398b287b984b083b08282618231b48021803210b398b984b083b08282618231b48021803210b398b287b9848764b08282618231762121803210826186412180a1656594619482644281826186414260
private theorem box27758_13_gram39_checked : box27758_13_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram39_run (by decide +kernel)

def box27758_13_gram37 : Tree 12 := .split 19 0xb083854153418490609443814281408182718261864180318490619481938093439195419031 4 6 (-131401637969665) box27758_13_gram38 box27758_13_gram39
private theorem box27758_13_gram37_checked : box27758_13_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram37_run box27758_13_gram37_left_eq box27758_13_gram37_right_eq box27758_13_gram38_checked box27758_13_gram39_checked

def box27758_13_gram31 : Tree 12 := .split 0 0x0 1 9 (189860125100616) box27758_13_gram32 box27758_13_gram37
private theorem box27758_13_gram31_checked : box27758_13_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram31_run box27758_13_gram31_left_eq box27758_13_gram31_right_eq box27758_13_gram32_checked box27758_13_gram37_checked

def box27758_13_gram25 : Tree 12 := .split 6 0x849040818031819380919541 4 6 (-142481401950509) box27758_13_gram26 box27758_13_gram31
private theorem box27758_13_gram25_checked : box27758_13_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram25_run box27758_13_gram25_left_eq box27758_13_gram25_right_eq box27758_13_gram26_checked box27758_13_gram31_checked

def box27758_13_gram13 : Tree 12 := .split 0 0x0 1 9 (170760264365659) box27758_13_gram14 box27758_13_gram25
private theorem box27758_13_gram13_checked : box27758_13_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram13_run box27758_13_gram13_left_eq box27758_13_gram13_right_eq box27758_13_gram14_checked box27758_13_gram25_checked

def box27758_13_gram11 : Tree 12 := .split 2 0x85418193 4 6 (-164640929912197) box27758_13_gram12 box27758_13_gram13
theorem box27758_13_gram11_checked : box27758_13_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram11_run box27758_13_gram11_left_eq box27758_13_gram11_right_eq box27758_13_gram12_checked box27758_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
