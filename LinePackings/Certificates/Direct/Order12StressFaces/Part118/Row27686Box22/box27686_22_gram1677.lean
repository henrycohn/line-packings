module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1639_right.bind (run row27686Orientation.signs 10 0x76a23210a273217332102173a471a37192302130))).map Grid.toRows)
private def box27686_22_gram1677_run0 : Option (Grid 12) := box27686_22_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1677_run0_eq : (box27686_22_gram1639_right.bind (run row27686Orientation.signs 10 0x76a23210a273217332102173a471a37192302130)) = box27686_22_gram1677_run0 := by decide +kernel

private theorem box27686_22_gram1677_run : box27686_22_gram1639_right.bind (run row27686Orientation.signs 10 0x76a23210a273217332102173a471a37192302130) = box27686_22_gram1677_run0 :=
  box27686_22_gram1677_run0_eq

private def box27686_22_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1677_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram1677_left : Option (Grid 12) := box27686_22_gram1677_leftRows.map Grid.ofRows
private theorem box27686_22_gram1677_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1677_run0 0 0 3 7 (53975386756422) false = box27686_22_gram1677_left := by decide +kernel

private def box27686_22_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1677_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram1677_right : Option (Grid 12) := box27686_22_gram1677_rightRows.map Grid.ofRows
private theorem box27686_22_gram1677_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1677_run0 0 0 3 7 (53975386756422) true = box27686_22_gram1677_right := by decide +kernel

private def box27686_22_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1677_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635232105273537121306320321043a775a321736072a3717031))).map Grid.toRows)
private def box27686_22_gram1678_run0 : Option (Grid 12) := box27686_22_gram1678_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1678_run0_eq : (box27686_22_gram1677_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635232105273537121306320321043a775a321736072a3717031)) = box27686_22_gram1678_run0 := by decide +kernel

private theorem box27686_22_gram1678_run : box27686_22_gram1677_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635232105273537121306320321043a775a321736072a3717031) = box27686_22_gram1678_run0 :=
  box27686_22_gram1678_run0_eq

private def box27686_22_gram1678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1678_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1678_left : Option (Grid 12) := box27686_22_gram1678_leftRows.map Grid.ofRows
private theorem box27686_22_gram1678_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1678_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1678_left := by decide +kernel

private def box27686_22_gram1678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1678_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1678_right : Option (Grid 12) := box27686_22_gram1678_rightRows.map Grid.ofRows
private theorem box27686_22_gram1678_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1678_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1678_right := by decide +kernel

private def box27686_22_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1678_left.bind (run row27686Orientation.signs 26 0x21735371762132a06175957475a3a2732173547153719731762132a075a3a2732173403132a0a273a0739143a072a37143717031))).map Grid.toRows)
private def box27686_22_gram1679_run0 : Option (Grid 12) := box27686_22_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1679_run0_eq : (box27686_22_gram1678_left.bind (run row27686Orientation.signs 26 0x21735371762132a06175957475a3a2732173547153719731762132a075a3a2732173403132a0a273a0739143a072a37143717031)) = box27686_22_gram1679_run0 := by decide +kernel

private theorem box27686_22_gram1679_run : box27686_22_gram1678_left.bind (run row27686Orientation.signs 26 0x21735371762132a06175957475a3a2732173547153719731762132a075a3a2732173403132a0a273a0739143a072a37143717031) = box27686_22_gram1679_run0 :=
  box27686_22_gram1679_run0_eq

private def box27686_22_gram1679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1679_run0 0 0 1 10 (150223089805714) false).map Grid.toRows)
private def box27686_22_gram1679_left : Option (Grid 12) := box27686_22_gram1679_leftRows.map Grid.ofRows
private theorem box27686_22_gram1679_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1679_run0 0 0 1 10 (150223089805714) false = box27686_22_gram1679_left := by decide +kernel

private def box27686_22_gram1679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1679_run0 0 0 1 10 (150223089805714) true).map Grid.toRows)
private def box27686_22_gram1679_right : Option (Grid 12) := box27686_22_gram1679_rightRows.map Grid.ofRows
private theorem box27686_22_gram1679_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1679_run0 0 0 1 10 (150223089805714) true = box27686_22_gram1679_right := by decide +kernel

private def box27686_22_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1679_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_22_gram1680_run0 : Option (Grid 12) := box27686_22_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1680_run0_eq : (box27686_22_gram1679_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram1680_run0 := by decide +kernel

private theorem box27686_22_gram1680_run : box27686_22_gram1679_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram1680_run0 :=
  box27686_22_gram1680_run0_eq

private def box27686_22_gram1680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1680_run0 0 0 3 7 (48049963321352) false).map Grid.toRows)
private def box27686_22_gram1680_left : Option (Grid 12) := box27686_22_gram1680_leftRows.map Grid.ofRows
private theorem box27686_22_gram1680_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1680_run0 0 0 3 7 (48049963321352) false = box27686_22_gram1680_left := by decide +kernel

private def box27686_22_gram1680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1680_run0 0 0 3 7 (48049963321352) true).map Grid.toRows)
private def box27686_22_gram1680_right : Option (Grid 12) := box27686_22_gram1680_rightRows.map Grid.ofRows
private theorem box27686_22_gram1680_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1680_run0 0 0 3 7 (48049963321352) true = box27686_22_gram1680_right := by decide +kernel

private def box27686_22_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1680_left.bind (run row27686Orientation.signs 32 0x8621914061a575a390a3857382738173217387a1a62132a0a94090a3a2738173217387a182a1a05132a0a94090a3a273217350735371403132a0a94087a375a3a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1681_run0 : Option (Grid 12) := box27686_22_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1681_run0_eq : (box27686_22_gram1680_left.bind (run row27686Orientation.signs 32 0x8621914061a575a390a3857382738173217387a1a62132a0a94090a3a2738173217387a182a1a05132a0a94090a3a273217350735371403132a0a94087a375a3a0739143a072a371537143717031)) = box27686_22_gram1681_run0 := by decide +kernel

private def box27686_22_gram1681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1681_run0.bind (run row27686Orientation.signs 7 0x8621914061a575a390a385738273))).map Grid.toRows)
private def box27686_22_gram1681_run32 : Option (Grid 12) := box27686_22_gram1681_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1681_run32_eq : (box27686_22_gram1681_run0.bind (run row27686Orientation.signs 7 0x8621914061a575a390a385738273)) = box27686_22_gram1681_run32 := by decide +kernel

private theorem box27686_22_gram1681_run : box27686_22_gram1680_left.bind (run row27686Orientation.signs 39 0x8621914061a575a390a3857382738173217387a1a62132a0a94090a3a2738173217387a182a1a05132a0a94090a3a273217350735371403132a0a94087a375a3a0739143a072a371537143717031) = box27686_22_gram1681_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x8621914061a575a390a3857382738173217387a1a62132a0a94090a3a2738173217387a182a1a05132a0a94090a3a273217350735371403132a0a94087a375a3a0739143a072a371537143717031 box27686_22_gram1681_run0_eq (box27686_22_gram1681_run32_eq)

private def box27686_22_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1681_run32 0 0 1 7 (-42609135311018) false).map Grid.toRows)
private def box27686_22_gram1681_left : Option (Grid 12) := box27686_22_gram1681_leftRows.map Grid.ofRows
private theorem box27686_22_gram1681_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1681_run32 0 0 1 7 (-42609135311018) false = box27686_22_gram1681_left := by decide +kernel

private def box27686_22_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1681_run32 0 0 1 7 (-42609135311018) true).map Grid.toRows)
private def box27686_22_gram1681_right : Option (Grid 12) := box27686_22_gram1681_rightRows.map Grid.ofRows
private theorem box27686_22_gram1681_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1681_run32 0 0 1 7 (-42609135311018) true = box27686_22_gram1681_right := by decide +kernel

private def box27686_22_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1681_left.bind (run row27686Orientation.signs 28 0x81b6b1766175b79475a3b193b792b16297318621762192a0b39898b6b29692a32173a0739853954391439671a37153714371973170317621))).map Grid.toRows)
private def box27686_22_gram1682_run0 : Option (Grid 12) := box27686_22_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1682_run0_eq : (box27686_22_gram1681_left.bind (run row27686Orientation.signs 28 0x81b6b1766175b79475a3b193b792b16297318621762192a0b39898b6b29692a32173a0739853954391439671a37153714371973170317621)) = box27686_22_gram1682_run0 := by decide +kernel

private theorem box27686_22_gram1682_run : box27686_22_gram1681_left.bind (run row27686Orientation.signs 28 0x81b6b1766175b79475a3b193b792b16297318621762192a0b39898b6b29692a32173a0739853954391439671a37153714371973170317621) = box27686_22_gram1682_run0 :=
  box27686_22_gram1682_run0_eq

def box27686_22_gram1682 : Tree 12 := .close 28 0x81b6b1766175b79475a3b193b792b16297318621762192a0b39898b6b29692a32173a0739853954391439671a37153714371973170317621
private theorem box27686_22_gram1682_checked : box27686_22_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1681_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1682_run (by decide +kernel)

private def box27686_22_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1681_right.bind (run row27686Orientation.signs 30 0x81b6b1766175b79475a3b193b162b781537197318621762186b9b39898b6617575a38173217398539543914387a196715471a3715371437197317621))).map Grid.toRows)
private def box27686_22_gram1683_run0 : Option (Grid 12) := box27686_22_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1683_run0_eq : (box27686_22_gram1681_right.bind (run row27686Orientation.signs 30 0x81b6b1766175b79475a3b193b162b781537197318621762186b9b39898b6617575a38173217398539543914387a196715471a3715371437197317621)) = box27686_22_gram1683_run0 := by decide +kernel

private theorem box27686_22_gram1683_run : box27686_22_gram1681_right.bind (run row27686Orientation.signs 30 0x81b6b1766175b79475a3b193b162b781537197318621762186b9b39898b6617575a38173217398539543914387a196715471a3715371437197317621) = box27686_22_gram1683_run0 :=
  box27686_22_gram1683_run0_eq

def box27686_22_gram1683 : Tree 12 := .close 30 0x81b6b1766175b79475a3b193b162b781537197318621762186b9b39898b6617575a38173217398539543914387a196715471a3715371437197317621
private theorem box27686_22_gram1683_checked : box27686_22_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1681_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1683_run (by decide +kernel)

def box27686_22_gram1681 : Tree 12 := .split 39 0x8621914061a575a390a3857382738173217387a1a62132a0a94090a3a2738173217387a182a1a05132a0a94090a3a273217350735371403132a0a94087a375a3a0739143a072a371537143717031 1 7 (-42609135311018) box27686_22_gram1682 box27686_22_gram1683
private theorem box27686_22_gram1681_checked : box27686_22_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1680_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1681_run box27686_22_gram1681_left_eq box27686_22_gram1681_right_eq box27686_22_gram1682_checked box27686_22_gram1683_checked

private def box27686_22_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1680_right.bind (run row27686Orientation.signs 29 0x8621914061a5a62190a3857382738173217332a0a940a273a07387a182a17051403132a087a3a2732173a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1684_run0 : Option (Grid 12) := box27686_22_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1684_run0_eq : (box27686_22_gram1680_right.bind (run row27686Orientation.signs 29 0x8621914061a5a62190a3857382738173217332a0a940a273a07387a182a17051403132a087a3a2732173a07350739143a072a371537143717031)) = box27686_22_gram1684_run0 := by decide +kernel

private theorem box27686_22_gram1684_run : box27686_22_gram1680_right.bind (run row27686Orientation.signs 29 0x8621914061a5a62190a3857382738173217332a0a940a273a07387a182a17051403132a087a3a2732173a07350739143a072a371537143717031) = box27686_22_gram1684_run0 :=
  box27686_22_gram1684_run0_eq

private def box27686_22_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1684_run0 0 0 1 7 (-42609135311018) false).map Grid.toRows)
private def box27686_22_gram1684_left : Option (Grid 12) := box27686_22_gram1684_leftRows.map Grid.ofRows
private theorem box27686_22_gram1684_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1684_run0 0 0 1 7 (-42609135311018) false = box27686_22_gram1684_left := by decide +kernel

private def box27686_22_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1684_run0 0 0 1 7 (-42609135311018) true).map Grid.toRows)
private def box27686_22_gram1684_right : Option (Grid 12) := box27686_22_gram1684_rightRows.map Grid.ofRows
private theorem box27686_22_gram1684_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1684_run0 0 0 1 7 (-42609135311018) true = box27686_22_gram1684_right := by decide +kernel

private def box27686_22_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1684_left.bind (run row27686Orientation.signs 31 0x81b6b17661a5b794b193b792b1629731a6218621762186b9b39898b6b296617592a3a2738173217398539543914375a196715471a3715371437197317621))).map Grid.toRows)
private def box27686_22_gram1685_run0 : Option (Grid 12) := box27686_22_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1685_run0_eq : (box27686_22_gram1684_left.bind (run row27686Orientation.signs 31 0x81b6b17661a5b794b193b792b1629731a6218621762186b9b39898b6b296617592a3a2738173217398539543914375a196715471a3715371437197317621)) = box27686_22_gram1685_run0 := by decide +kernel

private theorem box27686_22_gram1685_run : box27686_22_gram1684_left.bind (run row27686Orientation.signs 31 0x81b6b17661a5b794b193b792b1629731a6218621762186b9b39898b6b296617592a3a2738173217398539543914375a196715471a3715371437197317621) = box27686_22_gram1685_run0 :=
  box27686_22_gram1685_run0_eq

def box27686_22_gram1685 : Tree 12 := .close 31 0x81b6b17661a5b794b193b792b1629731a6218621762186b9b39898b6b296617592a3a2738173217398539543914375a196715471a3715371437197317621
private theorem box27686_22_gram1685_checked : box27686_22_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1684_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1685_run (by decide +kernel)

private def box27686_22_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1684_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6967163719731862186b998b6617598539543914375a196715371437197317621))).map Grid.toRows)
private def box27686_22_gram1686_run0 : Option (Grid 12) := box27686_22_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1686_run0_eq : (box27686_22_gram1684_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6967163719731862186b998b6617598539543914375a196715371437197317621)) = box27686_22_gram1686_run0 := by decide +kernel

private theorem box27686_22_gram1686_run : box27686_22_gram1684_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6967163719731862186b998b6617598539543914375a196715371437197317621) = box27686_22_gram1686_run0 :=
  box27686_22_gram1686_run0_eq

def box27686_22_gram1686 : Tree 12 := .close 20 0x63b996b8b39898b6967163719731862186b998b6617598539543914375a196715371437197317621
private theorem box27686_22_gram1686_checked : box27686_22_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1684_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1686_run (by decide +kernel)

def box27686_22_gram1684 : Tree 12 := .split 29 0x8621914061a5a62190a3857382738173217332a0a940a273a07387a182a17051403132a087a3a2732173a07350739143a072a371537143717031 1 7 (-42609135311018) box27686_22_gram1685 box27686_22_gram1686
private theorem box27686_22_gram1684_checked : box27686_22_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1680_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1684_run box27686_22_gram1684_left_eq box27686_22_gram1684_right_eq box27686_22_gram1685_checked box27686_22_gram1686_checked

def box27686_22_gram1680 : Tree 12 := .split 1 0x75a1 3 7 (48049963321352) box27686_22_gram1681 box27686_22_gram1684
private theorem box27686_22_gram1680_checked : box27686_22_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1679_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1680_run box27686_22_gram1680_left_eq box27686_22_gram1680_right_eq box27686_22_gram1681_checked box27686_22_gram1684_checked

private def box27686_22_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1679_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a296a2a6218621632192a032a0a94086b921a798b661a596a390a3a2738273217398a281a282a1a6218621632192a032a0a94063b981a721a76175b38475a390a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a3a2739753954387a154a1a471a371a031))).map Grid.toRows)
private def box27686_22_gram1687_run0 : Option (Grid 12) := box27686_22_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1687_run0_eq : (box27686_22_gram1679_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a296a2a6218621632192a032a0a94086b921a798b661a596a390a3a2738273217398a281a282a1a6218621632192a032a0a94063b981a721a76175b38475a390a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a3a2739753954387a154a1a471a371a031)) = box27686_22_gram1687_run0 := by decide +kernel

private def box27686_22_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1687_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a296a2a6218621632192a032a0a94086b921a798b661a596a390a3a2738273217398a281a282a1a6218621632192a032a0a94063b981a721a7))).map Grid.toRows)
private def box27686_22_gram1687_run32 : Option (Grid 12) := box27686_22_gram1687_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1687_run32_eq : (box27686_22_gram1687_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a296a2a6218621632192a032a0a94086b921a798b661a596a390a3a2738273217398a281a282a1a6218621632192a032a0a94063b981a721a7)) = box27686_22_gram1687_run32 := by decide +kernel

private def box27686_22_gram1687_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1687_run32.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_22_gram1687_run64 : Option (Grid 12) := box27686_22_gram1687_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1687_run64_eq : (box27686_22_gram1687_run32.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_22_gram1687_run64 := by decide +kernel

private theorem box27686_22_gram1687_run : box27686_22_gram1679_right.bind (run row27686Orientation.signs 65 0x63b996b8b39898b698a296a2a6218621632192a032a0a94086b921a798b661a596a390a3a2738273217398a281a282a1a6218621632192a032a0a94063b981a721a76175b38475a390a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a3a2739753954387a154a1a471a371a031) = box27686_22_gram1687_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b996b8b39898b698a296a2a6218621632192a032a0a94086b921a798b661a596a390a3a2738273217398a281a282a1a6218621632192a032a0a94063b981a721a76175b38475a390a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a3a2739753954387a154a1a471a371a031 box27686_22_gram1687_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b698a296a2a6218621632192a032a0a94086b921a798b661a596a390a3a2738273217398a281a282a1a6218621632192a032a0a94063b981a721a7 box27686_22_gram1687_run32_eq (box27686_22_gram1687_run64_eq))

def box27686_22_gram1687 : Tree 12 := .close 65 0x63b996b8b39898b698a296a2a6218621632192a032a0a94086b921a798b661a596a390a3a2738273217398a281a282a1a6218621632192a032a0a94063b981a721a76175b38475a390a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a3a2739753954387a154a1a471a371a031
private theorem box27686_22_gram1687_checked : box27686_22_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1679_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1687_run (by decide +kernel)

def box27686_22_gram1679 : Tree 12 := .split 26 0x21735371762132a06175957475a3a2732173547153719731762132a075a3a2732173403132a0a273a0739143a072a37143717031 1 10 (150223089805714) box27686_22_gram1680 box27686_22_gram1687
private theorem box27686_22_gram1679_checked : box27686_22_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1678_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1679_run box27686_22_gram1679_left_eq box27686_22_gram1679_right_eq box27686_22_gram1680_checked box27686_22_gram1687_checked

private def box27686_22_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1678_right.bind (run row27686Orientation.signs 32 0xb296964064909640647590a360527621a940213061755031762192a032a0213042a721a7b79490a3b193a2738273527332a0a940b38475a3a2735073914364a154a1647153719731a031403184a743a7a6756175a17487a375a39143a07287a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_22_gram1688_run0 : Option (Grid 12) := box27686_22_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1688_run0_eq : (box27686_22_gram1678_right.bind (run row27686Orientation.signs 32 0xb296964064909640647590a360527621a940213061755031762192a032a0213042a721a7b79490a3b193a2738273527332a0a940b38475a3a2735073914364a154a1647153719731a031403184a743a7a6756175a17487a375a39143a07287a1a4715471a3715371437170317621)) = box27686_22_gram1688_run0 := by decide +kernel

private def box27686_22_gram1688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1688_run0.bind (run row27686Orientation.signs 23 0xb296964064909640647590a360527621a940213061755031762192a032a0213042a721a7b79490a3b193a2738273))).map Grid.toRows)
private def box27686_22_gram1688_run32 : Option (Grid 12) := box27686_22_gram1688_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1688_run32_eq : (box27686_22_gram1688_run0.bind (run row27686Orientation.signs 23 0xb296964064909640647590a360527621a940213061755031762192a032a0213042a721a7b79490a3b193a2738273)) = box27686_22_gram1688_run32 := by decide +kernel

private theorem box27686_22_gram1688_run : box27686_22_gram1678_right.bind (run row27686Orientation.signs 55 0xb296964064909640647590a360527621a940213061755031762192a032a0213042a721a7b79490a3b193a2738273527332a0a940b38475a3a2735073914364a154a1647153719731a031403184a743a7a6756175a17487a375a39143a07287a1a4715471a3715371437170317621) = box27686_22_gram1688_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb296964064909640647590a360527621a940213061755031762192a032a0213042a721a7b79490a3b193a2738273527332a0a940b38475a3a2735073914364a154a1647153719731a031403184a743a7a6756175a17487a375a39143a07287a1a4715471a3715371437170317621 box27686_22_gram1688_run0_eq (box27686_22_gram1688_run32_eq)

private def box27686_22_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1688_run32 0 0 1 10 (146884974709284) false).map Grid.toRows)
private def box27686_22_gram1688_left : Option (Grid 12) := box27686_22_gram1688_leftRows.map Grid.ofRows
private theorem box27686_22_gram1688_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1688_run32 0 0 1 10 (146884974709284) false = box27686_22_gram1688_left := by decide +kernel

private def box27686_22_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1688_run32 0 0 1 10 (146884974709284) true).map Grid.toRows)
private def box27686_22_gram1688_right : Option (Grid 12) := box27686_22_gram1688_rightRows.map Grid.ofRows
private theorem box27686_22_gram1688_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1688_run32 0 0 1 10 (146884974709284) true = box27686_22_gram1688_right := by decide +kernel

private def box27686_22_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1688_left.bind (run row27686Orientation.signs 25 0x21b6b264b493b193b283b371b176b162b7817621213021a7b296a2738173b16292a032a096406475617587a175a154a1a031))).map Grid.toRows)
private def box27686_22_gram1689_run0 : Option (Grid 12) := box27686_22_gram1689_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1689_run0_eq : (box27686_22_gram1688_left.bind (run row27686Orientation.signs 25 0x21b6b264b493b193b283b371b176b162b7817621213021a7b296a2738173b16292a032a096406475617587a175a154a1a031)) = box27686_22_gram1689_run0 := by decide +kernel

private theorem box27686_22_gram1689_run : box27686_22_gram1688_left.bind (run row27686Orientation.signs 25 0x21b6b264b493b193b283b371b176b162b7817621213021a7b296a2738173b16292a032a096406475617587a175a154a1a031) = box27686_22_gram1689_run0 :=
  box27686_22_gram1689_run0_eq

def box27686_22_gram1689 : Tree 12 := .close 25 0x21b6b264b493b193b283b371b176b162b7817621213021a7b296a2738173b16292a032a096406475617587a175a154a1a031
private theorem box27686_22_gram1689_checked : box27686_22_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1688_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1689_run (by decide +kernel)

private def box27686_22_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1688_right.bind (run row27686Orientation.signs 32 0x21b6b276b17661a5b175b765b794b294a17497a375a392a321a3b593b493b193b573a273a6539143a372a6327632b78153715341762142a032a0a940954063b943a742a781a721a763756175b384957475a390a350a3a27384a287a154a182a142a1a471a371a031))).map Grid.toRows)
private def box27686_22_gram1690_run0 : Option (Grid 12) := box27686_22_gram1690_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1690_run0_eq : (box27686_22_gram1688_right.bind (run row27686Orientation.signs 32 0x21b6b276b17661a5b175b765b794b294a17497a375a392a321a3b593b493b193b573a273a6539143a372a6327632b78153715341762142a032a0a940954063b943a742a781a721a763756175b384957475a390a350a3a27384a287a154a182a142a1a471a371a031)) = box27686_22_gram1690_run0 := by decide +kernel

private def box27686_22_gram1690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1690_run0.bind (run row27686Orientation.signs 20 0x21b6b276b17661a5b175b765b794b294a17497a375a392a321a3b593b493b193b573a273a6539143))).map Grid.toRows)
private def box27686_22_gram1690_run32 : Option (Grid 12) := box27686_22_gram1690_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1690_run32_eq : (box27686_22_gram1690_run0.bind (run row27686Orientation.signs 20 0x21b6b276b17661a5b175b765b794b294a17497a375a392a321a3b593b493b193b573a273a6539143)) = box27686_22_gram1690_run32 := by decide +kernel

private theorem box27686_22_gram1690_run : box27686_22_gram1688_right.bind (run row27686Orientation.signs 52 0x21b6b276b17661a5b175b765b794b294a17497a375a392a321a3b593b493b193b573a273a6539143a372a6327632b78153715341762142a032a0a940954063b943a742a781a721a763756175b384957475a390a350a3a27384a287a154a182a142a1a471a371a031) = box27686_22_gram1690_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x21b6b276b17661a5b175b765b794b294a17497a375a392a321a3b593b493b193b573a273a6539143a372a6327632b78153715341762142a032a0a940954063b943a742a781a721a763756175b384957475a390a350a3a27384a287a154a182a142a1a471a371a031 box27686_22_gram1690_run0_eq (box27686_22_gram1690_run32_eq)

def box27686_22_gram1690 : Tree 12 := .close 52 0x21b6b276b17661a5b175b765b794b294a17497a375a392a321a3b593b493b193b573a273a6539143a372a6327632b78153715341762142a032a0a940954063b943a742a781a721a763756175b384957475a390a350a3a27384a287a154a182a142a1a471a371a031
private theorem box27686_22_gram1690_checked : box27686_22_gram1690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1688_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1690_run (by decide +kernel)

def box27686_22_gram1688 : Tree 12 := .split 55 0xb296964064909640647590a360527621a940213061755031762192a032a0213042a721a7b79490a3b193a2738273527332a0a940b38475a3a2735073914364a154a1647153719731a031403184a743a7a6756175a17487a375a39143a07287a1a4715471a3715371437170317621 1 10 (146884974709284) box27686_22_gram1689 box27686_22_gram1690
private theorem box27686_22_gram1688_checked : box27686_22_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1678_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1688_run box27686_22_gram1688_left_eq box27686_22_gram1688_right_eq box27686_22_gram1689_checked box27686_22_gram1690_checked

def box27686_22_gram1678 : Tree 12 := .split 16 0x61a5a6537653635232105273537121306320321043a775a321736072a3717031 1 7 (-36904747009045) box27686_22_gram1679 box27686_22_gram1688
private theorem box27686_22_gram1678_checked : box27686_22_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1677_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1678_run box27686_22_gram1678_left_eq box27686_22_gram1678_right_eq box27686_22_gram1679_checked box27686_22_gram1688_checked

private def box27686_22_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1677_right.bind (run row27686Orientation.signs 16 0x5273537132a0213075a3a27332a05371a03143a775a3a2736372a072a3717031))).map Grid.toRows)
private def box27686_22_gram1691_run0 : Option (Grid 12) := box27686_22_gram1691_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1691_run0_eq : (box27686_22_gram1677_right.bind (run row27686Orientation.signs 16 0x5273537132a0213075a3a27332a05371a03143a775a3a2736372a072a3717031)) = box27686_22_gram1691_run0 := by decide +kernel

private theorem box27686_22_gram1691_run : box27686_22_gram1677_right.bind (run row27686Orientation.signs 16 0x5273537132a0213075a3a27332a05371a03143a775a3a2736372a072a3717031) = box27686_22_gram1691_run0 :=
  box27686_22_gram1691_run0_eq

private def box27686_22_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1691_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1691_left : Option (Grid 12) := box27686_22_gram1691_leftRows.map Grid.ofRows
private theorem box27686_22_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1691_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1691_left := by decide +kernel

private def box27686_22_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1691_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1691_right : Option (Grid 12) := box27686_22_gram1691_rightRows.map Grid.ofRows
private theorem box27686_22_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1691_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1691_right := by decide +kernel

private def box27686_22_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1691_left.bind (run row27686Orientation.signs 16 0x32a0a2732173403132a061a5a273a073a6537653a0726352a371537143717031))).map Grid.toRows)
private def box27686_22_gram1692_run0 : Option (Grid 12) := box27686_22_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1692_run0_eq : (box27686_22_gram1691_left.bind (run row27686Orientation.signs 16 0x32a0a2732173403132a061a5a273a073a6537653a0726352a371537143717031)) = box27686_22_gram1692_run0 := by decide +kernel

private theorem box27686_22_gram1692_run : box27686_22_gram1691_left.bind (run row27686Orientation.signs 16 0x32a0a2732173403132a061a5a273a073a6537653a0726352a371537143717031) = box27686_22_gram1692_run0 :=
  box27686_22_gram1692_run0_eq

private def box27686_22_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1692_run0 0 0 1 10 (150223089805714) false).map Grid.toRows)
private def box27686_22_gram1692_left : Option (Grid 12) := box27686_22_gram1692_leftRows.map Grid.ofRows
private theorem box27686_22_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1692_run0 0 0 1 10 (150223089805714) false = box27686_22_gram1692_left := by decide +kernel

private def box27686_22_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1692_run0 0 0 1 10 (150223089805714) true).map Grid.toRows)
private def box27686_22_gram1692_right : Option (Grid 12) := box27686_22_gram1692_rightRows.map Grid.ofRows
private theorem box27686_22_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1692_run0 0 0 1 10 (150223089805714) true = box27686_22_gram1692_right := by decide +kernel

private def box27686_22_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1692_left.bind (run row27686Orientation.signs 8 0x32a0a051705150315073537187a175a1))).map Grid.toRows)
private def box27686_22_gram1693_run0 : Option (Grid 12) := box27686_22_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1693_run0_eq : (box27686_22_gram1692_left.bind (run row27686Orientation.signs 8 0x32a0a051705150315073537187a175a1)) = box27686_22_gram1693_run0 := by decide +kernel

private theorem box27686_22_gram1693_run : box27686_22_gram1692_left.bind (run row27686Orientation.signs 8 0x32a0a051705150315073537187a175a1) = box27686_22_gram1693_run0 :=
  box27686_22_gram1693_run0_eq

private def box27686_22_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1693_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1693_left : Option (Grid 12) := box27686_22_gram1693_leftRows.map Grid.ofRows
private theorem box27686_22_gram1693_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1693_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1693_left := by decide +kernel

private def box27686_22_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1693_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1693_right : Option (Grid 12) := box27686_22_gram1693_rightRows.map Grid.ofRows
private theorem box27686_22_gram1693_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1693_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1693_right := by decide +kernel

private def box27686_22_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1693_left.bind (run row27686Orientation.signs 32 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a721a798b661a587a390a3a2738273817321738073a37287a182a1967170519731a6218621762132a0a9409840914084a721a761a587a390a3a273827381732173a07380735073a37282a17051a62132a0a94021a7617587a390a3a2732173a0735073a37270514031762132a0a940a273a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1694_run0 : Option (Grid 12) := box27686_22_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1694_run0_eq : (box27686_22_gram1693_left.bind (run row27686Orientation.signs 32 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a721a798b661a587a390a3a2738273817321738073a37287a182a1967170519731a6218621762132a0a9409840914084a721a761a587a390a3a273827381732173a07380735073a37282a17051a62132a0a94021a7617587a390a3a2732173a0735073a37270514031762132a0a940a273a07350739143a072a371537143717031)) = box27686_22_gram1694_run0 := by decide +kernel

private def box27686_22_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1694_run0.bind (run row27686Orientation.signs 32 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a721a798b661a587a390a3a2738273817321738073a37287a182a1967170519731a6218621762132a0a9409840914084a721a761a587a390a3a273827381732173))).map Grid.toRows)
private def box27686_22_gram1694_run32 : Option (Grid 12) := box27686_22_gram1694_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1694_run32_eq : (box27686_22_gram1694_run0.bind (run row27686Orientation.signs 32 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a721a798b661a587a390a3a2738273817321738073a37287a182a1967170519731a6218621762132a0a9409840914084a721a761a587a390a3a273827381732173)) = box27686_22_gram1694_run32 := by decide +kernel

private def box27686_22_gram1694_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1694_run32.bind (run row27686Orientation.signs 31 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a7))).map Grid.toRows)
private def box27686_22_gram1694_run64 : Option (Grid 12) := box27686_22_gram1694_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1694_run64_eq : (box27686_22_gram1694_run32.bind (run row27686Orientation.signs 31 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a7)) = box27686_22_gram1694_run64 := by decide +kernel

private theorem box27686_22_gram1694_run : box27686_22_gram1693_left.bind (run row27686Orientation.signs 95 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a721a798b661a587a390a3a2738273817321738073a37287a182a1967170519731a6218621762132a0a9409840914084a721a761a587a390a3a273827381732173a07380735073a37282a17051a62132a0a94021a7617587a390a3a2732173a0735073a37270514031762132a0a940a273a07350739143a072a371537143717031) = box27686_22_gram1694_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a721a798b661a587a390a3a2738273817321738073a37287a182a1967170519731a6218621762132a0a9409840914084a721a761a587a390a3a273827381732173a07380735073a37282a17051a62132a0a94021a7617587a390a3a2732173a0735073a37270514031762132a0a940a273a07350739143a072a371537143717031 box27686_22_gram1694_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a721a798b661a587a390a3a2738273817321738073a37287a182a1967170519731a6218621762132a0a9409840914084a721a761a587a390a3a273827381732173 box27686_22_gram1694_run32_eq (box27686_22_gram1694_run64_eq))

def box27686_22_gram1694 : Tree 12 := .close 95 0xb3a6ba96ba8686a5637596a375a3a6738573a963a653a382a372873276326371826186b963b996b8b39898b661a59671a6218621762132a0984086b984a721a798b661a587a390a3a2738273817321738073a37287a182a1967170519731a6218621762132a0a9409840914084a721a761a587a390a3a273827381732173a07380735073a37282a17051a62132a0a94021a7617587a390a3a2732173a0735073a37270514031762132a0a940a273a07350739143a072a371537143717031
private theorem box27686_22_gram1694_checked : box27686_22_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1693_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1694_run (by decide +kernel)

private def box27686_22_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1693_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a382a390a380a3a273827381732173a37282a197314031762132a0a94087a3a2732173a07380739143a372a072a37143717031))).map Grid.toRows)
private def box27686_22_gram1695_run0 : Option (Grid 12) := box27686_22_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1695_run0_eq : (box27686_22_gram1693_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a382a390a380a3a273827381732173a37282a197314031762132a0a94087a3a2732173a07380739143a372a072a37143717031)) = box27686_22_gram1695_run0 := by decide +kernel

private def box27686_22_gram1695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1695_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967186217621))).map Grid.toRows)
private def box27686_22_gram1695_run32 : Option (Grid 12) := box27686_22_gram1695_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1695_run32_eq : (box27686_22_gram1695_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967186217621)) = box27686_22_gram1695_run32 := by decide +kernel

private theorem box27686_22_gram1695_run : box27686_22_gram1693_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a382a390a380a3a273827381732173a37282a197314031762132a0a94087a3a2732173a07380739143a372a072a37143717031) = box27686_22_gram1695_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a382a390a380a3a273827381732173a37282a197314031762132a0a94087a3a2732173a07380739143a372a072a37143717031 box27686_22_gram1695_run0_eq (box27686_22_gram1695_run32_eq)

def box27686_22_gram1695 : Tree 12 := .close 39 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a382a390a380a3a273827381732173a37282a197314031762132a0a94087a3a2732173a07380739143a372a072a37143717031
private theorem box27686_22_gram1695_checked : box27686_22_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1693_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1695_run (by decide +kernel)

def box27686_22_gram1693 : Tree 12 := .split 8 0x32a0a051705150315073537187a175a1 3 7 (59900810191492) box27686_22_gram1694 box27686_22_gram1695
private theorem box27686_22_gram1693_checked : box27686_22_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1692_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1693_run box27686_22_gram1693_left_eq box27686_22_gram1693_right_eq box27686_22_gram1694_checked box27686_22_gram1695_checked

private def box27686_22_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1692_right.bind (run row27686Orientation.signs 32 0x409884a798b6867587a396a385a375a380a38573a07370a2a672a37287a185715371a0314031a6217621a3216321a94098402130321084a743a732a781a721a7617587a375a390a380a3a273a37287a15371a0317621a32132a0a9402130321032a721a7a27375a180a1a471a371a031))).map Grid.toRows)
private def box27686_22_gram1696_run0 : Option (Grid 12) := box27686_22_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1696_run0_eq : (box27686_22_gram1692_right.bind (run row27686Orientation.signs 32 0x409884a798b6867587a396a385a375a380a38573a07370a2a672a37287a185715371a0314031a6217621a3216321a94098402130321084a743a732a781a721a7617587a375a390a380a3a273a37287a15371a0317621a32132a0a9402130321032a721a7a27375a180a1a471a371a031)) = box27686_22_gram1696_run0 := by decide +kernel

private def box27686_22_gram1696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1696_run0.bind (run row27686Orientation.signs 24 0x409884a798b6867587a396a385a375a380a38573a07370a2a672a37287a185715371a0314031a6217621a3216321a940))).map Grid.toRows)
private def box27686_22_gram1696_run32 : Option (Grid 12) := box27686_22_gram1696_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1696_run32_eq : (box27686_22_gram1696_run0.bind (run row27686Orientation.signs 24 0x409884a798b6867587a396a385a375a380a38573a07370a2a672a37287a185715371a0314031a6217621a3216321a940)) = box27686_22_gram1696_run32 := by decide +kernel

private theorem box27686_22_gram1696_run : box27686_22_gram1692_right.bind (run row27686Orientation.signs 56 0x409884a798b6867587a396a385a375a380a38573a07370a2a672a37287a185715371a0314031a6217621a3216321a94098402130321084a743a732a781a721a7617587a375a390a380a3a273a37287a15371a0317621a32132a0a9402130321032a721a7a27375a180a1a471a371a031) = box27686_22_gram1696_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x409884a798b6867587a396a385a375a380a38573a07370a2a672a37287a185715371a0314031a6217621a3216321a94098402130321084a743a732a781a721a7617587a375a390a380a3a273a37287a15371a0317621a32132a0a9402130321032a721a7a27375a180a1a471a371a031 box27686_22_gram1696_run0_eq (box27686_22_gram1696_run32_eq)

def box27686_22_gram1696 : Tree 12 := .close 56 0x409884a798b6867587a396a385a375a380a38573a07370a2a672a37287a185715371a0314031a6217621a3216321a94098402130321084a743a732a781a721a7617587a375a390a380a3a273a37287a15371a0317621a32132a0a9402130321032a721a7a27375a180a1a471a371a031
private theorem box27686_22_gram1696_checked : box27686_22_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1692_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1696_run (by decide +kernel)

def box27686_22_gram1692 : Tree 12 := .split 16 0x32a0a2732173403132a061a5a273a073a6537653a0726352a371537143717031 1 10 (150223089805714) box27686_22_gram1693 box27686_22_gram1696
private theorem box27686_22_gram1692_checked : box27686_22_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1691_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1692_run box27686_22_gram1692_left_eq box27686_22_gram1692_right_eq box27686_22_gram1693_checked box27686_22_gram1696_checked

private def box27686_22_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1691_right.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371762132a09840964084a721a76475617587a375a390a380a3a27381732173a37287a164a154a1647153715341a0314031a6217621602132a0a94043a721a76175a17487a375a3a2732173a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031))).map Grid.toRows)
private def box27686_22_gram1697_run0 : Option (Grid 12) := box27686_22_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1697_run0_eq : (box27686_22_gram1691_right.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371762132a09840964084a721a76475617587a375a390a380a3a27381732173a37287a164a154a1647153715341a0314031a6217621602132a0a94043a721a76175a17487a375a3a2732173a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031)) = box27686_22_gram1697_run0 := by decide +kernel

private def box27686_22_gram1697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1697_run0.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371762132a09840964084a721a76475617587a375a390a380a3a27381732173a37287a164a154a1647153715341a0314031a6217621602132a0a94043a721a76175))).map Grid.toRows)
private def box27686_22_gram1697_run32 : Option (Grid 12) := box27686_22_gram1697_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1697_run32_eq : (box27686_22_gram1697_run0.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371762132a09840964084a721a76475617587a375a390a380a3a27381732173a37287a164a154a1647153715341a0314031a6217621602132a0a94043a721a76175)) = box27686_22_gram1697_run32 := by decide +kernel

private def box27686_22_gram1697_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1697_run32.bind (run row27686Orientation.signs 19 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371))).map Grid.toRows)
private def box27686_22_gram1697_run64 : Option (Grid 12) := box27686_22_gram1697_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1697_run64_eq : (box27686_22_gram1697_run32.bind (run row27686Orientation.signs 19 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371)) = box27686_22_gram1697_run64 := by decide +kernel

private theorem box27686_22_gram1697_run : box27686_22_gram1691_right.bind (run row27686Orientation.signs 83 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371762132a09840964084a721a76475617587a375a390a380a3a27381732173a37287a164a154a1647153715341a0314031a6217621602132a0a94043a721a76175a17487a375a3a2732173a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031) = box27686_22_gram1697_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371762132a09840964084a721a76475617587a375a390a380a3a27381732173a37287a164a154a1647153715341a0314031a6217621602132a0a94043a721a76175a17487a375a3a2732173a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031 box27686_22_gram1697_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371762132a09840964084a721a76475617587a375a390a380a3a27381732173a37287a164a154a1647153715341a0314031a6217621602132a0a94043a721a76175 box27686_22_gram1697_run32_eq (box27686_22_gram1697_run64_eq))

def box27686_22_gram1697 : Tree 12 := .close 83 0x81628132826132a086b996b821a798b6617575a382a3a273827381732173a37287a186715371762132a09840964084a721a76475617587a375a390a380a3a27381732173a37287a164a154a1647153715341a0314031a6217621602132a0a94043a721a76175a17487a375a3a2732173a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031
private theorem box27686_22_gram1697_checked : box27686_22_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1691_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1697_run (by decide +kernel)

def box27686_22_gram1691 : Tree 12 := .split 16 0x5273537132a0213075a3a27332a05371a03143a775a3a2736372a072a3717031 1 7 (-36904747009045) box27686_22_gram1692 box27686_22_gram1697
private theorem box27686_22_gram1691_checked : box27686_22_gram1691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1677_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1691_run box27686_22_gram1691_left_eq box27686_22_gram1691_right_eq box27686_22_gram1692_checked box27686_22_gram1697_checked

def box27686_22_gram1677 : Tree 12 := .split 10 0x76a23210a273217332102173a471a37192302130 3 7 (53975386756422) box27686_22_gram1678 box27686_22_gram1691
theorem box27686_22_gram1677_checked : box27686_22_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1639_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1677_run box27686_22_gram1677_left_eq box27686_22_gram1677_right_eq box27686_22_gram1678_checked box27686_22_gram1691_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
