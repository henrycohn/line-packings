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
private def box27686_22_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1718_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_22_gram1736_run0 : Option (Grid 12) := box27686_22_gram1736_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1736_run0_eq : (box27686_22_gram1718_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram1736_run0 := by decide +kernel

private theorem box27686_22_gram1736_run : box27686_22_gram1718_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram1736_run0 :=
  box27686_22_gram1736_run0_eq

private def box27686_22_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1736_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1736_left : Option (Grid 12) := box27686_22_gram1736_leftRows.map Grid.ofRows
private theorem box27686_22_gram1736_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1736_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1736_left := by decide +kernel

private def box27686_22_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1736_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1736_right : Option (Grid 12) := box27686_22_gram1736_rightRows.map Grid.ofRows
private theorem box27686_22_gram1736_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1736_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1736_right := by decide +kernel

private theorem box27686_22_gram1737_run : box27686_22_gram1736_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1736_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1736_left

private def box27686_22_gram1737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1736_left 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1737_left : Option (Grid 12) := box27686_22_gram1737_leftRows.map Grid.ofRows
private theorem box27686_22_gram1737_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1736_left 0 0 1 7 (-82539853424831) false = box27686_22_gram1737_left := by decide +kernel

private def box27686_22_gram1737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1736_left 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1737_right : Option (Grid 12) := box27686_22_gram1737_rightRows.map Grid.ofRows
private theorem box27686_22_gram1737_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1736_left 0 0 1 7 (-82539853424831) true = box27686_22_gram1737_right := by decide +kernel

private def box27686_22_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1737_left.bind (run row27686Orientation.signs 15 0x637232708073765363725371705140313270507375a14371327175317031))).map Grid.toRows)
private def box27686_22_gram1738_run0 : Option (Grid 12) := box27686_22_gram1738_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1738_run0_eq : (box27686_22_gram1737_left.bind (run row27686Orientation.signs 15 0x637232708073765363725371705140313270507375a14371327175317031)) = box27686_22_gram1738_run0 := by decide +kernel

private theorem box27686_22_gram1738_run : box27686_22_gram1737_left.bind (run row27686Orientation.signs 15 0x637232708073765363725371705140313270507375a14371327175317031) = box27686_22_gram1738_run0 :=
  box27686_22_gram1738_run0_eq

private def box27686_22_gram1738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1738_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1738_left : Option (Grid 12) := box27686_22_gram1738_leftRows.map Grid.ofRows
private theorem box27686_22_gram1738_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1738_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1738_left := by decide +kernel

private def box27686_22_gram1738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1738_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1738_right : Option (Grid 12) := box27686_22_gram1738_rightRows.map Grid.ofRows
private theorem box27686_22_gram1738_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1738_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1738_right := by decide +kernel

private def box27686_22_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1738_left.bind (run row27686Orientation.signs 32 0x98b696718621762182a09840213086b996b861a590a384938073914396718271a6218621762198a084a082a032a0a9409740213043a761a587a390a387938193a9839873a273807376539143a3514351a05150314031a6213270a94098409740213084a761a5a37587a390a380a3a273a65363525471537143517051a34184a0a940a3755273a07375a154a1a471a351a051))).map Grid.toRows)
private def box27686_22_gram1739_run0 : Option (Grid 12) := box27686_22_gram1739_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1739_run0_eq : (box27686_22_gram1738_left.bind (run row27686Orientation.signs 32 0x98b696718621762182a09840213086b996b861a590a384938073914396718271a6218621762198a084a082a032a0a9409740213043a761a587a390a387938193a9839873a273807376539143a3514351a05150314031a6213270a94098409740213084a761a5a37587a390a380a3a273a65363525471537143517051a34184a0a940a3755273a07375a154a1a471a351a051)) = box27686_22_gram1739_run0 := by decide +kernel

private def box27686_22_gram1739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1739_run0.bind (run row27686Orientation.signs 32 0x98b696718621762182a09840213086b996b861a590a384938073914396718271a6218621762198a084a082a032a0a9409740213043a761a587a390a387938193a9839873a273807376539143a3514351a051))).map Grid.toRows)
private def box27686_22_gram1739_run32 : Option (Grid 12) := box27686_22_gram1739_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1739_run32_eq : (box27686_22_gram1739_run0.bind (run row27686Orientation.signs 32 0x98b696718621762182a09840213086b996b861a590a384938073914396718271a6218621762198a084a082a032a0a9409740213043a761a587a390a387938193a9839873a273807376539143a3514351a051)) = box27686_22_gram1739_run32 := by decide +kernel

private def box27686_22_gram1739_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1739_run32.bind (run row27686Orientation.signs 9 0x98b696718621762182a09840213086b996b8))).map Grid.toRows)
private def box27686_22_gram1739_run64 : Option (Grid 12) := box27686_22_gram1739_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1739_run64_eq : (box27686_22_gram1739_run32.bind (run row27686Orientation.signs 9 0x98b696718621762182a09840213086b996b8)) = box27686_22_gram1739_run64 := by decide +kernel

private theorem box27686_22_gram1739_run : box27686_22_gram1738_left.bind (run row27686Orientation.signs 73 0x98b696718621762182a09840213086b996b861a590a384938073914396718271a6218621762198a084a082a032a0a9409740213043a761a587a390a387938193a9839873a273807376539143a3514351a05150314031a6213270a94098409740213084a761a5a37587a390a380a3a273a65363525471537143517051a34184a0a940a3755273a07375a154a1a471a351a051) = box27686_22_gram1739_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x98b696718621762182a09840213086b996b861a590a384938073914396718271a6218621762198a084a082a032a0a9409740213043a761a587a390a387938193a9839873a273807376539143a3514351a05150314031a6213270a94098409740213084a761a5a37587a390a380a3a273a65363525471537143517051a34184a0a940a3755273a07375a154a1a471a351a051 box27686_22_gram1739_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x98b696718621762182a09840213086b996b861a590a384938073914396718271a6218621762198a084a082a032a0a9409740213043a761a587a390a387938193a9839873a273807376539143a3514351a051 box27686_22_gram1739_run32_eq (box27686_22_gram1739_run64_eq))

def box27686_22_gram1739 : Tree 12 := .close 73 0x98b696718621762182a09840213086b996b861a590a384938073914396718271a6218621762198a084a082a032a0a9409740213043a761a587a390a387938193a9839873a273807376539143a3514351a05150314031a6213270a94098409740213084a761a5a37587a390a380a3a273a65363525471537143517051a34184a0a940a3755273a07375a154a1a471a351a051
private theorem box27686_22_gram1739_checked : box27686_22_gram1739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1738_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1739_run (by decide +kernel)

private def box27686_22_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1738_right.bind (run row27686Orientation.signs 3 0xa751753171a5))).map Grid.toRows)
private def box27686_22_gram1740_run0 : Option (Grid 12) := box27686_22_gram1740_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1740_run0_eq : (box27686_22_gram1738_right.bind (run row27686Orientation.signs 3 0xa751753171a5)) = box27686_22_gram1740_run0 := by decide +kernel

private theorem box27686_22_gram1740_run : box27686_22_gram1738_right.bind (run row27686Orientation.signs 3 0xa751753171a5) = box27686_22_gram1740_run0 :=
  box27686_22_gram1740_run0_eq

def box27686_22_gram1740 : Tree 12 := .close 3 0xa751753171a5
private theorem box27686_22_gram1740_checked : box27686_22_gram1740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1738_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1740_run (by decide +kernel)

def box27686_22_gram1738 : Tree 12 := .split 15 0x637232708073765363725371705140313270507375a14371327175317031 1 10 (150992513048507) box27686_22_gram1739 box27686_22_gram1740
private theorem box27686_22_gram1738_checked : box27686_22_gram1738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1737_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1738_run box27686_22_gram1738_left_eq box27686_22_gram1738_right_eq box27686_22_gram1739_checked box27686_22_gram1740_checked

private def box27686_22_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1737_right.bind (run row27686Orientation.signs 5 0x50313270507353717031))).map Grid.toRows)
private def box27686_22_gram1741_run0 : Option (Grid 12) := box27686_22_gram1741_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1741_run0_eq : (box27686_22_gram1737_right.bind (run row27686Orientation.signs 5 0x50313270507353717031)) = box27686_22_gram1741_run0 := by decide +kernel

private theorem box27686_22_gram1741_run : box27686_22_gram1737_right.bind (run row27686Orientation.signs 5 0x50313270507353717031) = box27686_22_gram1741_run0 :=
  box27686_22_gram1741_run0_eq

private def box27686_22_gram1741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1741_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1741_left : Option (Grid 12) := box27686_22_gram1741_leftRows.map Grid.ofRows
private theorem box27686_22_gram1741_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1741_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1741_left := by decide +kernel

private def box27686_22_gram1741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1741_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1741_right : Option (Grid 12) := box27686_22_gram1741_rightRows.map Grid.ofRows
private theorem box27686_22_gram1741_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1741_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1741_right := by decide +kernel

private def box27686_22_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1741_left.bind (run row27686Orientation.signs 9 0x76536372a05150315371705175a182a1a471))).map Grid.toRows)
private def box27686_22_gram1742_run0 : Option (Grid 12) := box27686_22_gram1742_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1742_run0_eq : (box27686_22_gram1741_left.bind (run row27686Orientation.signs 9 0x76536372a05150315371705175a182a1a471)) = box27686_22_gram1742_run0 := by decide +kernel

private theorem box27686_22_gram1742_run : box27686_22_gram1741_left.bind (run row27686Orientation.signs 9 0x76536372a05150315371705175a182a1a471) = box27686_22_gram1742_run0 :=
  box27686_22_gram1742_run0_eq

private def box27686_22_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1742_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1742_left : Option (Grid 12) := box27686_22_gram1742_leftRows.map Grid.ofRows
private theorem box27686_22_gram1742_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1742_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1742_left := by decide +kernel

private def box27686_22_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1742_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1742_right : Option (Grid 12) := box27686_22_gram1742_rightRows.map Grid.ofRows
private theorem box27686_22_gram1742_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1742_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1742_right := by decide +kernel

private def box27686_22_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1742_left.bind (run row27686Orientation.signs 32 0x7062769160819761602186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a273a6537653635295719840974084938273527321738073914390436372403132a03270984084a743a787a38073a37153717031))).map Grid.toRows)
private def box27686_22_gram1743_run0 : Option (Grid 12) := box27686_22_gram1743_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1743_run0_eq : (box27686_22_gram1742_left.bind (run row27686Orientation.signs 32 0x7062769160819761602186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a273a6537653635295719840974084938273527321738073914390436372403132a03270984084a743a787a38073a37153717031)) = box27686_22_gram1743_run0 := by decide +kernel

private def box27686_22_gram1743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1743_run0.bind (run row27686Orientation.signs 18 0x7062769160819761602186b996b898b661a59671a6218621762186b961a596759671a621))).map Grid.toRows)
private def box27686_22_gram1743_run32 : Option (Grid 12) := box27686_22_gram1743_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1743_run32_eq : (box27686_22_gram1743_run0.bind (run row27686Orientation.signs 18 0x7062769160819761602186b996b898b661a59671a6218621762186b961a596759671a621)) = box27686_22_gram1743_run32 := by decide +kernel

private theorem box27686_22_gram1743_run : box27686_22_gram1742_left.bind (run row27686Orientation.signs 50 0x7062769160819761602186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a273a6537653635295719840974084938273527321738073914390436372403132a03270984084a743a787a38073a37153717031) = box27686_22_gram1743_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x7062769160819761602186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a273a6537653635295719840974084938273527321738073914390436372403132a03270984084a743a787a38073a37153717031 box27686_22_gram1743_run0_eq (box27686_22_gram1743_run32_eq)

def box27686_22_gram1743 : Tree 12 := .close 50 0x7062769160819761602186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a273a6537653635295719840974084938273527321738073914390436372403132a03270984084a743a787a38073a37153717031
private theorem box27686_22_gram1743_checked : box27686_22_gram1743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1742_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1743_run (by decide +kernel)

private def box27686_22_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1742_right.bind (run row27686Orientation.signs 32 0xa083a073a38270828072826186b996b898b661a59671a6218621762186b961a596759671a621762161a58193987376539571a62198a082a0a940974061a5a27321738073a6539143904363524031327043a787a352736372a371537132717051753170313270))).map Grid.toRows)
private def box27686_22_gram1744_run0 : Option (Grid 12) := box27686_22_gram1744_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1744_run0_eq : (box27686_22_gram1742_right.bind (run row27686Orientation.signs 32 0xa083a073a38270828072826186b996b898b661a59671a6218621762186b961a596759671a621762161a58193987376539571a62198a082a0a940974061a5a27321738073a6539143904363524031327043a787a352736372a371537132717051753170313270)) = box27686_22_gram1744_run0 := by decide +kernel

private def box27686_22_gram1744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1744_run0.bind (run row27686Orientation.signs 19 0xa083a073a38270828072826186b996b898b661a59671a6218621762186b961a596759671a621))).map Grid.toRows)
private def box27686_22_gram1744_run32 : Option (Grid 12) := box27686_22_gram1744_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1744_run32_eq : (box27686_22_gram1744_run0.bind (run row27686Orientation.signs 19 0xa083a073a38270828072826186b996b898b661a59671a6218621762186b961a596759671a621)) = box27686_22_gram1744_run32 := by decide +kernel

private theorem box27686_22_gram1744_run : box27686_22_gram1742_right.bind (run row27686Orientation.signs 51 0xa083a073a38270828072826186b996b898b661a59671a6218621762186b961a596759671a621762161a58193987376539571a62198a082a0a940974061a5a27321738073a6539143904363524031327043a787a352736372a371537132717051753170313270) = box27686_22_gram1744_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa083a073a38270828072826186b996b898b661a59671a6218621762186b961a596759671a621762161a58193987376539571a62198a082a0a940974061a5a27321738073a6539143904363524031327043a787a352736372a371537132717051753170313270 box27686_22_gram1744_run0_eq (box27686_22_gram1744_run32_eq)

def box27686_22_gram1744 : Tree 12 := .close 51 0xa083a073a38270828072826186b996b898b661a59671a6218621762186b961a596759671a621762161a58193987376539571a62198a082a0a940974061a5a27321738073a6539143904363524031327043a787a352736372a371537132717051753170313270
private theorem box27686_22_gram1744_checked : box27686_22_gram1744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1742_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1744_run (by decide +kernel)

def box27686_22_gram1742 : Tree 12 := .split 9 0x76536372a05150315371705175a182a1a471 3 7 (71751657061631) box27686_22_gram1743 box27686_22_gram1744
private theorem box27686_22_gram1742_checked : box27686_22_gram1742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1741_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1742_run box27686_22_gram1742_left_eq box27686_22_gram1742_right_eq box27686_22_gram1743_checked box27686_22_gram1744_checked

private def box27686_22_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1741_right.bind (run row27686Orientation.signs 32 0x84a761a5a273a62161a52173807387a1a62132a061a58193a2732173a62132a0984084a761a5a2732173807387a1a62161a58193a621984084a761a5a62161a58073a653635287a132a08193a27352732173637232a0984084a732a787a380a38493a273807376536372a351a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a371))).map Grid.toRows)
private def box27686_22_gram1745_run0 : Option (Grid 12) := box27686_22_gram1745_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1745_run0_eq : (box27686_22_gram1741_right.bind (run row27686Orientation.signs 32 0x84a761a5a273a62161a52173807387a1a62132a061a58193a2732173a62132a0984084a761a5a2732173807387a1a62161a58193a621984084a761a5a62161a58073a653635287a132a08193a27352732173637232a0984084a732a787a380a38493a273807376536372a351a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a371)) = box27686_22_gram1745_run0 := by decide +kernel

private def box27686_22_gram1745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1745_run0.bind (run row27686Orientation.signs 32 0x84a761a5a273a62161a52173807387a1a62132a061a58193a2732173a62132a0984084a761a5a2732173807387a1a62161a58193a621984084a761a5a62161a58073a653635287a132a08193a27352732173637232a09840))).map Grid.toRows)
private def box27686_22_gram1745_run32 : Option (Grid 12) := box27686_22_gram1745_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1745_run32_eq : (box27686_22_gram1745_run0.bind (run row27686Orientation.signs 32 0x84a761a5a273a62161a52173807387a1a62132a061a58193a2732173a62132a0984084a761a5a2732173807387a1a62161a58193a621984084a761a5a62161a58073a653635287a132a08193a27352732173637232a09840)) = box27686_22_gram1745_run32 := by decide +kernel

private def box27686_22_gram1745_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1745_run32.bind (run row27686Orientation.signs 12 0x84a761a5a273a62161a52173807387a1a62132a061a58193))).map Grid.toRows)
private def box27686_22_gram1745_run64 : Option (Grid 12) := box27686_22_gram1745_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1745_run64_eq : (box27686_22_gram1745_run32.bind (run row27686Orientation.signs 12 0x84a761a5a273a62161a52173807387a1a62132a061a58193)) = box27686_22_gram1745_run64 := by decide +kernel

private theorem box27686_22_gram1745_run : box27686_22_gram1741_right.bind (run row27686Orientation.signs 76 0x84a761a5a273a62161a52173807387a1a62132a061a58193a2732173a62132a0984084a761a5a2732173807387a1a62161a58193a621984084a761a5a62161a58073a653635287a132a08193a27352732173637232a0984084a732a787a380a38493a273807376536372a351a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a371) = box27686_22_gram1745_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x84a761a5a273a62161a52173807387a1a62132a061a58193a2732173a62132a0984084a761a5a2732173807387a1a62161a58193a621984084a761a5a62161a58073a653635287a132a08193a27352732173637232a0984084a732a787a380a38493a273807376536372a351a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a371 box27686_22_gram1745_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x84a761a5a273a62161a52173807387a1a62132a061a58193a2732173a62132a0984084a761a5a2732173807387a1a62161a58193a621984084a761a5a62161a58073a653635287a132a08193a27352732173637232a09840 box27686_22_gram1745_run32_eq (box27686_22_gram1745_run64_eq))

private def box27686_22_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1745_run64 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1745_left : Option (Grid 12) := box27686_22_gram1745_leftRows.map Grid.ofRows
private theorem box27686_22_gram1745_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1745_run64 0 0 3 7 (71751657061631) false = box27686_22_gram1745_left := by decide +kernel

private def box27686_22_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1745_run64 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1745_right : Option (Grid 12) := box27686_22_gram1745_rightRows.map Grid.ofRows
private theorem box27686_22_gram1745_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1745_run64 0 0 3 7 (71751657061631) true = box27686_22_gram1745_right := by decide +kernel

private def box27686_22_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1745_left.bind (run row27686Orientation.signs 30 0x96b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a787a3a27321737031))).map Grid.toRows)
private def box27686_22_gram1746_run0 : Option (Grid 12) := box27686_22_gram1746_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1746_run0_eq : (box27686_22_gram1745_left.bind (run row27686Orientation.signs 30 0x96b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a787a3a27321737031)) = box27686_22_gram1746_run0 := by decide +kernel

private theorem box27686_22_gram1746_run : box27686_22_gram1745_left.bind (run row27686Orientation.signs 30 0x96b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a787a3a27321737031) = box27686_22_gram1746_run0 :=
  box27686_22_gram1746_run0_eq

def box27686_22_gram1746 : Tree 12 := .close 30 0x96b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a787a3a27321737031
private theorem box27686_22_gram1746_checked : box27686_22_gram1746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1745_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1746_run (by decide +kernel)

private def box27686_22_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1745_right.bind (run row27686Orientation.signs 32 0x409884a798b698738073904380a287329671826140318621762132a09740213086b996b843a732a798b661a587a381939873a2738273914390439671a451a351a051543150314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a6539671637153713271705175317031a621762132709840))).map Grid.toRows)
private def box27686_22_gram1747_run0 : Option (Grid 12) := box27686_22_gram1747_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1747_run0_eq : (box27686_22_gram1745_right.bind (run row27686Orientation.signs 32 0x409884a798b698738073904380a287329671826140318621762132a09740213086b996b843a732a798b661a587a381939873a2738273914390439671a451a351a051543150314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a6539671637153713271705175317031a621762132709840)) = box27686_22_gram1747_run0 := by decide +kernel

private def box27686_22_gram1747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1747_run0.bind (run row27686Orientation.signs 32 0x409884a798b698738073904380a287329671826140318621762132a09740213086b996b843a732a798b661a587a381939873a2738273914390439671a451a351))).map Grid.toRows)
private def box27686_22_gram1747_run32 : Option (Grid 12) := box27686_22_gram1747_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1747_run32_eq : (box27686_22_gram1747_run0.bind (run row27686Orientation.signs 32 0x409884a798b698738073904380a287329671826140318621762132a09740213086b996b843a732a798b661a587a381939873a2738273914390439671a451a351)) = box27686_22_gram1747_run32 := by decide +kernel

private theorem box27686_22_gram1747_run : box27686_22_gram1745_right.bind (run row27686Orientation.signs 64 0x409884a798b698738073904380a287329671826140318621762132a09740213086b996b843a732a798b661a587a381939873a2738273914390439671a451a351a051543150314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a6539671637153713271705175317031a621762132709840) = box27686_22_gram1747_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x409884a798b698738073904380a287329671826140318621762132a09740213086b996b843a732a798b661a587a381939873a2738273914390439671a451a351a051543150314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a6539671637153713271705175317031a621762132709840 box27686_22_gram1747_run0_eq (box27686_22_gram1747_run32_eq)

def box27686_22_gram1747 : Tree 12 := .close 64 0x409884a798b698738073904380a287329671826140318621762132a09740213086b996b843a732a798b661a587a381939873a2738273914390439671a451a351a051543150314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a6539671637153713271705175317031a621762132709840
private theorem box27686_22_gram1747_checked : box27686_22_gram1747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1745_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1747_run (by decide +kernel)

def box27686_22_gram1745 : Tree 12 := .split 76 0x84a761a5a273a62161a52173807387a1a62132a061a58193a2732173a62132a0984084a761a5a2732173807387a1a62161a58193a621984084a761a5a62161a58073a653635287a132a08193a27352732173637232a0984084a732a787a380a38493a273807376536372a351a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a371 3 7 (71751657061631) box27686_22_gram1746 box27686_22_gram1747
private theorem box27686_22_gram1745_checked : box27686_22_gram1745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1741_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1745_run box27686_22_gram1745_left_eq box27686_22_gram1745_right_eq box27686_22_gram1746_checked box27686_22_gram1747_checked

def box27686_22_gram1741 : Tree 12 := .split 5 0x50313270507353717031 1 10 (150992513048507) box27686_22_gram1742 box27686_22_gram1745
private theorem box27686_22_gram1741_checked : box27686_22_gram1741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1737_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1741_run box27686_22_gram1741_left_eq box27686_22_gram1741_right_eq box27686_22_gram1742_checked box27686_22_gram1745_checked

def box27686_22_gram1737 : Tree 12 := .split 0 0x0 1 7 (-82539853424831) box27686_22_gram1738 box27686_22_gram1741
private theorem box27686_22_gram1737_checked : box27686_22_gram1737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1736_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1737_run box27686_22_gram1737_left_eq box27686_22_gram1737_right_eq box27686_22_gram1738_checked box27686_22_gram1741_checked

private def box27686_22_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1736_right.bind (run row27686Orientation.signs 3 0x507332717531))).map Grid.toRows)
private def box27686_22_gram1748_run0 : Option (Grid 12) := box27686_22_gram1748_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1748_run0_eq : (box27686_22_gram1736_right.bind (run row27686Orientation.signs 3 0x507332717531)) = box27686_22_gram1748_run0 := by decide +kernel

private theorem box27686_22_gram1748_run : box27686_22_gram1736_right.bind (run row27686Orientation.signs 3 0x507332717531) = box27686_22_gram1748_run0 :=
  box27686_22_gram1748_run0_eq

private def box27686_22_gram1748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1748_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1748_left : Option (Grid 12) := box27686_22_gram1748_leftRows.map Grid.ofRows
private theorem box27686_22_gram1748_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1748_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1748_left := by decide +kernel

private def box27686_22_gram1748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1748_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1748_right : Option (Grid 12) := box27686_22_gram1748_rightRows.map Grid.ofRows
private theorem box27686_22_gram1748_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1748_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1748_right := by decide +kernel

private def box27686_22_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1748_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_22_gram1749_run0 : Option (Grid 12) := box27686_22_gram1749_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1749_run0_eq : (box27686_22_gram1748_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_22_gram1749_run0 := by decide +kernel

private theorem box27686_22_gram1749_run : box27686_22_gram1748_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_22_gram1749_run0 :=
  box27686_22_gram1749_run0_eq

def box27686_22_gram1749 : Tree 12 := .close 2 0xa7517531
private theorem box27686_22_gram1749_checked : box27686_22_gram1749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1748_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1749_run (by decide +kernel)

private def box27686_22_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1748_right.bind (run row27686Orientation.signs 11 0x63725031327076536372537170513270807375a17031))).map Grid.toRows)
private def box27686_22_gram1750_run0 : Option (Grid 12) := box27686_22_gram1750_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1750_run0_eq : (box27686_22_gram1748_right.bind (run row27686Orientation.signs 11 0x63725031327076536372537170513270807375a17031)) = box27686_22_gram1750_run0 := by decide +kernel

private theorem box27686_22_gram1750_run : box27686_22_gram1748_right.bind (run row27686Orientation.signs 11 0x63725031327076536372537170513270807375a17031) = box27686_22_gram1750_run0 :=
  box27686_22_gram1750_run0_eq

private def box27686_22_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1750_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1750_left : Option (Grid 12) := box27686_22_gram1750_leftRows.map Grid.ofRows
private theorem box27686_22_gram1750_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1750_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1750_left := by decide +kernel

private def box27686_22_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1750_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1750_right : Option (Grid 12) := box27686_22_gram1750_rightRows.map Grid.ofRows
private theorem box27686_22_gram1750_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1750_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1750_right := by decide +kernel

private def box27686_22_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1750_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375984396718621762186b996b884a798b661a58732a671967182618621762186b961a596758193984395439143a6719571762198a084a082a0a940974043a761758493807391439043a4515431403176219840213084a743a761a587a3a273a653765390436352a451a3514351a051543150314031327043a7527354715371a4517051543143a775a1a471a371))).map Grid.toRows)
private def box27686_22_gram1751_run0 : Option (Grid 12) := box27686_22_gram1751_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1751_run0_eq : (box27686_22_gram1750_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375984396718621762186b996b884a798b661a58732a671967182618621762186b961a596758193984395439143a6719571762198a084a082a0a940974043a761758493807391439043a4515431403176219840213084a743a761a587a3a273a653765390436352a451a3514351a051543150314031327043a7527354715371a4517051543143a775a1a471a371)) = box27686_22_gram1751_run0 := by decide +kernel

private def box27686_22_gram1751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1751_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375984396718621762186b996b884a798b661a58732a671967182618621762186b961a596758193984395439143a6719571762198a084a082a0a940974043a761758493807391439043a4515431))).map Grid.toRows)
private def box27686_22_gram1751_run32 : Option (Grid 12) := box27686_22_gram1751_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1751_run32_eq : (box27686_22_gram1751_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375984396718621762186b996b884a798b661a58732a671967182618621762186b961a596758193984395439143a6719571762198a084a082a0a940974043a761758493807391439043a4515431)) = box27686_22_gram1751_run32 := by decide +kernel

private def box27686_22_gram1751_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1751_run32.bind (run row27686Orientation.signs 11 0x63b996b8b39898b66375984396718621762186b996b8))).map Grid.toRows)
private def box27686_22_gram1751_run64 : Option (Grid 12) := box27686_22_gram1751_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1751_run64_eq : (box27686_22_gram1751_run32.bind (run row27686Orientation.signs 11 0x63b996b8b39898b66375984396718621762186b996b8)) = box27686_22_gram1751_run64 := by decide +kernel

private theorem box27686_22_gram1751_run : box27686_22_gram1750_left.bind (run row27686Orientation.signs 75 0x63b996b8b39898b66375984396718621762186b996b884a798b661a58732a671967182618621762186b961a596758193984395439143a6719571762198a084a082a0a940974043a761758493807391439043a4515431403176219840213084a743a761a587a3a273a653765390436352a451a3514351a051543150314031327043a7527354715371a4517051543143a775a1a471a371) = box27686_22_gram1751_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x63b996b8b39898b66375984396718621762186b996b884a798b661a58732a671967182618621762186b961a596758193984395439143a6719571762198a084a082a0a940974043a761758493807391439043a4515431403176219840213084a743a761a587a3a273a653765390436352a451a3514351a051543150314031327043a7527354715371a4517051543143a775a1a471a371 box27686_22_gram1751_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b66375984396718621762186b996b884a798b661a58732a671967182618621762186b961a596758193984395439143a6719571762198a084a082a0a940974043a761758493807391439043a4515431 box27686_22_gram1751_run32_eq (box27686_22_gram1751_run64_eq))

def box27686_22_gram1751 : Tree 12 := .close 75 0x63b996b8b39898b66375984396718621762186b996b884a798b661a58732a671967182618621762186b961a596758193984395439143a6719571762198a084a082a0a940974043a761758493807391439043a4515431403176219840213084a743a761a587a3a273a653765390436352a451a3514351a051543150314031327043a7527354715371a4517051543143a775a1a471a371
private theorem box27686_22_gram1751_checked : box27686_22_gram1751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1750_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1751_run (by decide +kernel)

private def box27686_22_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1750_right.bind (run row27686Orientation.signs 32 0x98b6967595718621762182a0984097409540213086b984a732a761a59675975487a390a380a384938193a2738073954391439571a3514351a05150314031a621762132a0a94098409740213084a743a761a5a37587a3a273a6539143635254715371a45170515431403132a043a732a7a675a375a273527375a1a471a351a051))).map Grid.toRows)
private def box27686_22_gram1752_run0 : Option (Grid 12) := box27686_22_gram1752_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1752_run0_eq : (box27686_22_gram1750_right.bind (run row27686Orientation.signs 32 0x98b6967595718621762182a0984097409540213086b984a732a761a59675975487a390a380a384938193a2738073954391439571a3514351a05150314031a621762132a0a94098409740213084a743a761a5a37587a3a273a6539143635254715371a45170515431403132a043a732a7a675a375a273527375a1a471a351a051)) = box27686_22_gram1752_run0 := by decide +kernel

private def box27686_22_gram1752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1752_run0.bind (run row27686Orientation.signs 32 0x98b6967595718621762182a0984097409540213086b984a732a761a59675975487a390a380a384938193a2738073954391439571a3514351a05150314031a621))).map Grid.toRows)
private def box27686_22_gram1752_run32 : Option (Grid 12) := box27686_22_gram1752_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1752_run32_eq : (box27686_22_gram1752_run0.bind (run row27686Orientation.signs 32 0x98b6967595718621762182a0984097409540213086b984a732a761a59675975487a390a380a384938193a2738073954391439571a3514351a05150314031a621)) = box27686_22_gram1752_run32 := by decide +kernel

private theorem box27686_22_gram1752_run : box27686_22_gram1750_right.bind (run row27686Orientation.signs 64 0x98b6967595718621762182a0984097409540213086b984a732a761a59675975487a390a380a384938193a2738073954391439571a3514351a05150314031a621762132a0a94098409740213084a743a761a5a37587a3a273a6539143635254715371a45170515431403132a043a732a7a675a375a273527375a1a471a351a051) = box27686_22_gram1752_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x98b6967595718621762182a0984097409540213086b984a732a761a59675975487a390a380a384938193a2738073954391439571a3514351a05150314031a621762132a0a94098409740213084a743a761a5a37587a3a273a6539143635254715371a45170515431403132a043a732a7a675a375a273527375a1a471a351a051 box27686_22_gram1752_run0_eq (box27686_22_gram1752_run32_eq)

def box27686_22_gram1752 : Tree 12 := .close 64 0x98b6967595718621762182a0984097409540213086b984a732a761a59675975487a390a380a384938193a2738073954391439571a3514351a05150314031a621762132a0a94098409740213084a743a761a5a37587a3a273a6539143635254715371a45170515431403132a043a732a7a675a375a273527375a1a471a351a051
private theorem box27686_22_gram1752_checked : box27686_22_gram1752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1750_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1752_run (by decide +kernel)

def box27686_22_gram1750 : Tree 12 := .split 11 0x63725031327076536372537170513270807375a17031 1 10 (150992513048507) box27686_22_gram1751 box27686_22_gram1752
private theorem box27686_22_gram1750_checked : box27686_22_gram1750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1748_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1750_run box27686_22_gram1750_left_eq box27686_22_gram1750_right_eq box27686_22_gram1751_checked box27686_22_gram1752_checked

def box27686_22_gram1748 : Tree 12 := .split 3 0x507332717531 1 7 (-82539853424831) box27686_22_gram1749 box27686_22_gram1750
private theorem box27686_22_gram1748_checked : box27686_22_gram1748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1736_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1748_run box27686_22_gram1748_left_eq box27686_22_gram1748_right_eq box27686_22_gram1749_checked box27686_22_gram1750_checked

def box27686_22_gram1736 : Tree 12 := .split 1 0x75a1 3 7 (77677080496701) box27686_22_gram1737 box27686_22_gram1748
theorem box27686_22_gram1736_checked : box27686_22_gram1736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1718_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1736_run box27686_22_gram1736_left_eq box27686_22_gram1736_right_eq box27686_22_gram1737_checked box27686_22_gram1748_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
