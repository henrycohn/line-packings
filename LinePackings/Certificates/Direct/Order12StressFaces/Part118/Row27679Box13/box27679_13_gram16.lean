module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_13_gram16_run : box27679_13_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram15_left

private def box27679_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram15_left 0 0 3 4 (96238156907229) false).map Grid.toRows)
private def box27679_13_gram16_left : Option (Grid 12) := box27679_13_gram16_leftRows.map Grid.ofRows
private theorem box27679_13_gram16_left_eq : splitChild? row27679Orientation.signs box27679_13_gram15_left 0 0 3 4 (96238156907229) false = box27679_13_gram16_left := by decide +kernel

private def box27679_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram15_left 0 0 3 4 (96238156907229) true).map Grid.toRows)
private def box27679_13_gram16_right : Option (Grid 12) := box27679_13_gram16_rightRows.map Grid.ofRows
private theorem box27679_13_gram16_right_eq : splitChild? row27679Orientation.signs box27679_13_gram15_left 0 0 3 4 (96238156907229) true = box27679_13_gram16_right := by decide +kernel

private def box27679_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram16_left.bind (run row27679Orientation.signs 2 0x10959143))).map Grid.toRows)
private def box27679_13_gram17_run0 : Option (Grid 12) := box27679_13_gram17_run0Rows.map Grid.ofRows
private theorem box27679_13_gram17_run0_eq : (box27679_13_gram16_left.bind (run row27679Orientation.signs 2 0x10959143)) = box27679_13_gram17_run0 := by decide +kernel

private theorem box27679_13_gram17_run : box27679_13_gram16_left.bind (run row27679Orientation.signs 2 0x10959143) = box27679_13_gram17_run0 :=
  box27679_13_gram17_run0_eq

def box27679_13_gram17 : Tree 12 := .close 2 0x10959143
private theorem box27679_13_gram17_checked : box27679_13_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram17_run (by decide +kernel)

private theorem box27679_13_gram18_run : box27679_13_gram16_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram16_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram16_right

private def box27679_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram16_right 0 0 1 7 (-79697591578852) false).map Grid.toRows)
private def box27679_13_gram18_left : Option (Grid 12) := box27679_13_gram18_leftRows.map Grid.ofRows
private theorem box27679_13_gram18_left_eq : splitChild? row27679Orientation.signs box27679_13_gram16_right 0 0 1 7 (-79697591578852) false = box27679_13_gram18_left := by decide +kernel

private def box27679_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram16_right 0 0 1 7 (-79697591578852) true).map Grid.toRows)
private def box27679_13_gram18_right : Option (Grid 12) := box27679_13_gram18_rightRows.map Grid.ofRows
private theorem box27679_13_gram18_right_eq : splitChild? row27679Orientation.signs box27679_13_gram16_right 0 0 1 7 (-79697591578852) true = box27679_13_gram18_right := by decide +kernel

private def box27679_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram18_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27679_13_gram19_run0 : Option (Grid 12) := box27679_13_gram19_run0Rows.map Grid.ofRows
private theorem box27679_13_gram19_run0_eq : (box27679_13_gram18_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_13_gram19_run0 := by decide +kernel

private theorem box27679_13_gram19_run : box27679_13_gram18_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_13_gram19_run0 :=
  box27679_13_gram19_run0_eq

private def box27679_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram19_run0 0 0 3 4 (111457536298099) false).map Grid.toRows)
private def box27679_13_gram19_left : Option (Grid 12) := box27679_13_gram19_leftRows.map Grid.ofRows
private theorem box27679_13_gram19_left_eq : splitChild? row27679Orientation.signs box27679_13_gram19_run0 0 0 3 4 (111457536298099) false = box27679_13_gram19_left := by decide +kernel

private def box27679_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram19_run0 0 0 3 4 (111457536298099) true).map Grid.toRows)
private def box27679_13_gram19_right : Option (Grid 12) := box27679_13_gram19_rightRows.map Grid.ofRows
private theorem box27679_13_gram19_right_eq : splitChild? row27679Orientation.signs box27679_13_gram19_run0 0 0 3 4 (111457536298099) true = box27679_13_gram19_right := by decide +kernel

private def box27679_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram19_left.bind (run row27679Orientation.signs 32 0xa7517541a18771a5a17581939853758185a7a187a8658193984386438543847186b985a7a876a695819375639843b643864395415341984086408540609464935493865391439043804375417341643154314031))).map Grid.toRows)
private def box27679_13_gram20_run0 : Option (Grid 12) := box27679_13_gram20_run0Rows.map Grid.ofRows
private theorem box27679_13_gram20_run0_eq : (box27679_13_gram19_left.bind (run row27679Orientation.signs 32 0xa7517541a18771a5a17581939853758185a7a187a8658193984386438543847186b985a7a876a695819375639843b643864395415341984086408540609464935493865391439043804375417341643154314031)) = box27679_13_gram20_run0 := by decide +kernel

private def box27679_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram20_run0.bind (run row27679Orientation.signs 10 0xa7517541a18771a5a17581939853758185a7a187))).map Grid.toRows)
private def box27679_13_gram20_run32 : Option (Grid 12) := box27679_13_gram20_run32Rows.map Grid.ofRows
private theorem box27679_13_gram20_run32_eq : (box27679_13_gram20_run0.bind (run row27679Orientation.signs 10 0xa7517541a18771a5a17581939853758185a7a187)) = box27679_13_gram20_run32 := by decide +kernel

private theorem box27679_13_gram20_run : box27679_13_gram19_left.bind (run row27679Orientation.signs 42 0xa7517541a18771a5a17581939853758185a7a187a8658193984386438543847186b985a7a876a695819375639843b643864395415341984086408540609464935493865391439043804375417341643154314031) = box27679_13_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0xa7517541a18771a5a17581939853758185a7a187a8658193984386438543847186b985a7a876a695819375639843b643864395415341984086408540609464935493865391439043804375417341643154314031 box27679_13_gram20_run0_eq (box27679_13_gram20_run32_eq)

def box27679_13_gram20 : Tree 12 := .close 42 0xa7517541a18771a5a17581939853758185a7a187a8658193984386438543847186b985a7a876a695819375639843b643864395415341984086408540609464935493865391439043804375417341643154314031
private theorem box27679_13_gram20_checked : box27679_13_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram20_run (by decide +kernel)

private def box27679_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram19_right.bind (run row27679Orientation.signs 4 0x9143904380434031))).map Grid.toRows)
private def box27679_13_gram21_run0 : Option (Grid 12) := box27679_13_gram21_run0Rows.map Grid.ofRows
private theorem box27679_13_gram21_run0_eq : (box27679_13_gram19_right.bind (run row27679Orientation.signs 4 0x9143904380434031)) = box27679_13_gram21_run0 := by decide +kernel

private theorem box27679_13_gram21_run : box27679_13_gram19_right.bind (run row27679Orientation.signs 4 0x9143904380434031) = box27679_13_gram21_run0 :=
  box27679_13_gram21_run0_eq

private def box27679_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram21_run0 0 0 1 7 (-88366808158273) false).map Grid.toRows)
private def box27679_13_gram21_left : Option (Grid 12) := box27679_13_gram21_leftRows.map Grid.ofRows
private theorem box27679_13_gram21_left_eq : splitChild? row27679Orientation.signs box27679_13_gram21_run0 0 0 1 7 (-88366808158273) false = box27679_13_gram21_left := by decide +kernel

private def box27679_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram21_run0 0 0 1 7 (-88366808158273) true).map Grid.toRows)
private def box27679_13_gram21_right : Option (Grid 12) := box27679_13_gram21_rightRows.map Grid.ofRows
private theorem box27679_13_gram21_right_eq : splitChild? row27679Orientation.signs box27679_13_gram21_run0 0 0 1 7 (-88366808158273) true = box27679_13_gram21_right := by decide +kernel

private def box27679_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram21_left.bind (run row27679Orientation.signs 16 0xa4735471a38775635341a89754719840a3978073756384719741754173417041))).map Grid.toRows)
private def box27679_13_gram22_run0 : Option (Grid 12) := box27679_13_gram22_run0Rows.map Grid.ofRows
private theorem box27679_13_gram22_run0_eq : (box27679_13_gram21_left.bind (run row27679Orientation.signs 16 0xa4735471a38775635341a89754719840a3978073756384719741754173417041)) = box27679_13_gram22_run0 := by decide +kernel

private theorem box27679_13_gram22_run : box27679_13_gram21_left.bind (run row27679Orientation.signs 16 0xa4735471a38775635341a89754719840a3978073756384719741754173417041) = box27679_13_gram22_run0 :=
  box27679_13_gram22_run0_eq

private def box27679_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram22_run0 0 0 3 4 (119067225993534) false).map Grid.toRows)
private def box27679_13_gram22_left : Option (Grid 12) := box27679_13_gram22_leftRows.map Grid.ofRows
private theorem box27679_13_gram22_left_eq : splitChild? row27679Orientation.signs box27679_13_gram22_run0 0 0 3 4 (119067225993534) false = box27679_13_gram22_left := by decide +kernel

private def box27679_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram22_run0 0 0 3 4 (119067225993534) true).map Grid.toRows)
private def box27679_13_gram22_right : Option (Grid 12) := box27679_13_gram22_rightRows.map Grid.ofRows
private theorem box27679_13_gram22_right_eq : splitChild? row27679Orientation.signs box27679_13_gram22_run0 0 0 3 4 (119067225993534) true = box27679_13_gram22_right := by decide +kernel

private def box27679_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram22_left.bind (run row27679Orientation.signs 15 0x73a5a375a35475a3a471a397a387a175a8b47563a4537541734153415431))).map Grid.toRows)
private def box27679_13_gram23_run0 : Option (Grid 12) := box27679_13_gram23_run0Rows.map Grid.ofRows
private theorem box27679_13_gram23_run0_eq : (box27679_13_gram22_left.bind (run row27679Orientation.signs 15 0x73a5a375a35475a3a471a397a387a175a8b47563a4537541734153415431)) = box27679_13_gram23_run0 := by decide +kernel

private theorem box27679_13_gram23_run : box27679_13_gram22_left.bind (run row27679Orientation.signs 15 0x73a5a375a35475a3a471a397a387a175a8b47563a4537541734153415431) = box27679_13_gram23_run0 :=
  box27679_13_gram23_run0_eq

def box27679_13_gram23 : Tree 12 := .close 15 0x73a5a375a35475a3a471a397a387a175a8b47563a4537541734153415431
private theorem box27679_13_gram23_checked : box27679_13_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram23_run (by decide +kernel)

private def box27679_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram22_right.bind (run row27679Orientation.signs 30 0x73a5a35475a3a471a387a187a895a175a8b475a385938193a9739873a453957154719741984085a7a38775a380739843914390438043734170414031))).map Grid.toRows)
private def box27679_13_gram24_run0 : Option (Grid 12) := box27679_13_gram24_run0Rows.map Grid.ofRows
private theorem box27679_13_gram24_run0_eq : (box27679_13_gram22_right.bind (run row27679Orientation.signs 30 0x73a5a35475a3a471a387a187a895a175a8b475a385938193a9739873a453957154719741984085a7a38775a380739843914390438043734170414031)) = box27679_13_gram24_run0 := by decide +kernel

private theorem box27679_13_gram24_run : box27679_13_gram22_right.bind (run row27679Orientation.signs 30 0x73a5a35475a3a471a387a187a895a175a8b475a385938193a9739873a453957154719741984085a7a38775a380739843914390438043734170414031) = box27679_13_gram24_run0 :=
  box27679_13_gram24_run0_eq

def box27679_13_gram24 : Tree 12 := .close 30 0x73a5a35475a3a471a387a187a895a175a8b475a385938193a9739873a453957154719741984085a7a38775a380739843914390438043734170414031
private theorem box27679_13_gram24_checked : box27679_13_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram24_run (by decide +kernel)

def box27679_13_gram22 : Tree 12 := .split 16 0xa4735471a38775635341a89754719840a3978073756384719741754173417041 3 4 (119067225993534) box27679_13_gram23 box27679_13_gram24
private theorem box27679_13_gram22_checked : box27679_13_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram22_run box27679_13_gram22_left_eq box27679_13_gram22_right_eq box27679_13_gram23_checked box27679_13_gram24_checked

private def box27679_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram21_right.bind (run row27679Orientation.signs 5 0xa387a897987197417341))).map Grid.toRows)
private def box27679_13_gram25_run0 : Option (Grid 12) := box27679_13_gram25_run0Rows.map Grid.ofRows
private theorem box27679_13_gram25_run0_eq : (box27679_13_gram21_right.bind (run row27679Orientation.signs 5 0xa387a897987197417341)) = box27679_13_gram25_run0 := by decide +kernel

private theorem box27679_13_gram25_run : box27679_13_gram21_right.bind (run row27679Orientation.signs 5 0xa387a897987197417341) = box27679_13_gram25_run0 :=
  box27679_13_gram25_run0_eq

private def box27679_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram25_run0 0 0 3 4 (119067225993534) false).map Grid.toRows)
private def box27679_13_gram25_left : Option (Grid 12) := box27679_13_gram25_leftRows.map Grid.ofRows
private theorem box27679_13_gram25_left_eq : splitChild? row27679Orientation.signs box27679_13_gram25_run0 0 0 3 4 (119067225993534) false = box27679_13_gram25_left := by decide +kernel

private def box27679_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram25_run0 0 0 3 4 (119067225993534) true).map Grid.toRows)
private def box27679_13_gram25_right : Option (Grid 12) := box27679_13_gram25_rightRows.map Grid.ofRows
private theorem box27679_13_gram25_right_eq : splitChild? row27679Orientation.signs box27679_13_gram25_run0 0 0 3 4 (119067225993534) true = box27679_13_gram25_right := by decide +kernel

private def box27679_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram25_left.bind (run row27679Orientation.signs 32 0xa175a17475a1a471a451a187a895a175a8b475a38193a973a453984385439571857184715471851085a7a397a387a8b4a473817380737563914350437541734170415431))).map Grid.toRows)
private def box27679_13_gram26_run0 : Option (Grid 12) := box27679_13_gram26_run0Rows.map Grid.ofRows
private theorem box27679_13_gram26_run0_eq : (box27679_13_gram25_left.bind (run row27679Orientation.signs 32 0xa175a17475a1a471a451a187a895a175a8b475a38193a973a453984385439571857184715471851085a7a397a387a8b4a473817380737563914350437541734170415431)) = box27679_13_gram26_run0 := by decide +kernel

private def box27679_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram26_run0.bind (run row27679Orientation.signs 2 0xa175a174))).map Grid.toRows)
private def box27679_13_gram26_run32 : Option (Grid 12) := box27679_13_gram26_run32Rows.map Grid.ofRows
private theorem box27679_13_gram26_run32_eq : (box27679_13_gram26_run0.bind (run row27679Orientation.signs 2 0xa175a174)) = box27679_13_gram26_run32 := by decide +kernel

private theorem box27679_13_gram26_run : box27679_13_gram25_left.bind (run row27679Orientation.signs 34 0xa175a17475a1a471a451a187a895a175a8b475a38193a973a453984385439571857184715471851085a7a397a387a8b4a473817380737563914350437541734170415431) = box27679_13_gram26_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xa175a17475a1a471a451a187a895a175a8b475a38193a973a453984385439571857184715471851085a7a397a387a8b4a473817380737563914350437541734170415431 box27679_13_gram26_run0_eq (box27679_13_gram26_run32_eq)

def box27679_13_gram26 : Tree 12 := .close 34 0xa175a17475a1a471a451a187a895a175a8b475a38193a973a453984385439571857184715471851085a7a397a387a8b4a473817380737563914350437541734170415431
private theorem box27679_13_gram26_checked : box27679_13_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram26_run (by decide +kernel)

private def box27679_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram25_right.bind (run row27679Orientation.signs 32 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a6958695a395a17575a3b19381939843a971a871b5719571847154715341504121303210a387a187a895a175b384b18475a38193a9739843b781957185718471547153412130321085a7a397a387a8b4b184a07475a3b19381939873a453987184715471974190317031a397a387a8b4b384a47381737563b6439143327173414031))).map Grid.toRows)
private def box27679_13_gram27_run0 : Option (Grid 12) := box27679_13_gram27_run0Rows.map Grid.ofRows
private theorem box27679_13_gram27_run0_eq : (box27679_13_gram25_right.bind (run row27679Orientation.signs 32 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a6958695a395a17575a3b19381939843a971a871b5719571847154715341504121303210a387a187a895a175b384b18475a38193a9739843b781957185718471547153412130321085a7a397a387a8b4b184a07475a3b19381939873a453987184715471974190317031a397a387a8b4b384a47381737563b6439143327173414031)) = box27679_13_gram27_run0 := by decide +kernel

private def box27679_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram27_run0.bind (run row27679Orientation.signs 32 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a6958695a395a17575a3b19381939843a971a871b5719571847154715341504121303210a387a187a895a175b384b18475a38193a9739843b7819571857184715471))).map Grid.toRows)
private def box27679_13_gram27_run32 : Option (Grid 12) := box27679_13_gram27_run32Rows.map Grid.ofRows
private theorem box27679_13_gram27_run32_eq : (box27679_13_gram27_run0.bind (run row27679Orientation.signs 32 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a6958695a395a17575a3b19381939843a971a871b5719571847154715341504121303210a387a187a895a175b384b18475a38193a9739843b7819571857184715471)) = box27679_13_gram27_run32 := by decide +kernel

private def box27679_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram27_run32.bind (run row27679Orientation.signs 32 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a695))).map Grid.toRows)
private def box27679_13_gram27_run64 : Option (Grid 12) := box27679_13_gram27_run64Rows.map Grid.ofRows
private theorem box27679_13_gram27_run64_eq : (box27679_13_gram27_run32.bind (run row27679Orientation.signs 32 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a695)) = box27679_13_gram27_run64 := by decide +kernel

private def box27679_13_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram27_run64.bind (run row27679Orientation.signs 32 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387))).map Grid.toRows)
private def box27679_13_gram27_run96 : Option (Grid 12) := box27679_13_gram27_run96Rows.map Grid.ofRows
private theorem box27679_13_gram27_run96_eq : (box27679_13_gram27_run64.bind (run row27679Orientation.signs 32 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387)) = box27679_13_gram27_run96 := by decide +kernel

private def box27679_13_gram27_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram27_run96.bind (run row27679Orientation.signs 13 0xa074706360727062763276816081a451a051705132a086b963b9))).map Grid.toRows)
private def box27679_13_gram27_run128 : Option (Grid 12) := box27679_13_gram27_run128Rows.map Grid.ofRows
private theorem box27679_13_gram27_run128_eq : (box27679_13_gram27_run96.bind (run row27679Orientation.signs 13 0xa074706360727062763276816081a451a051705132a086b963b9)) = box27679_13_gram27_run128 := by decide +kernel

private theorem box27679_13_gram27_run : box27679_13_gram25_right.bind (run row27679Orientation.signs 141 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a6958695a395a17575a3b19381939843a971a871b5719571847154715341504121303210a387a187a895a175b384b18475a38193a9739843b781957185718471547153412130321085a7a397a387a8b4b184a07475a3b19381939873a453987184715471974190317031a397a387a8b4b384a47381737563b6439143327173414031) = box27679_13_gram27_run128 :=
  run_from_eq row27679Orientation.signs 32 109 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a6958695a395a17575a3b19381939843a971a871b5719571847154715341504121303210a387a187a895a175b384b18475a38193a9739843b781957185718471547153412130321085a7a397a387a8b4b184a07475a3b19381939873a453987184715471974190317031a397a387a8b4b384a47381737563b6439143327173414031 box27679_13_gram27_run0_eq (run_from_eq row27679Orientation.signs 32 77 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a6958695a395a17575a3b19381939843a971a871b5719571847154715341504121303210a387a187a895a175b384b18475a38193a9739843b7819571857184715471 box27679_13_gram27_run32_eq (run_from_eq row27679Orientation.signs 32 45 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a695 box27679_13_gram27_run64_eq (run_from_eq row27679Orientation.signs 32 13 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387 box27679_13_gram27_run96_eq (box27679_13_gram27_run128_eq))))

def box27679_13_gram27 : Tree 12 := .close 141 0xa074706360727062763276816081a451a051705132a086b963b9b398a387a2873287a187a087b3a561a5a6957385a375a17575a3819382739853984395718571a47184718261a05180517051534132a0218085ba86b9b5a9a387a287a187a08773a561a5a695a095a375a17575a381938273a95398539843b64380435481a871b571957184718261805153412130321085ba86b9b5a961a5a6958695a395a17575a3b19381939843a971a871b5719571847154715341504121303210a387a187a895a175b384b18475a38193a9739843b781957185718471547153412130321085a7a397a387a8b4b184a07475a3b19381939873a453987184715471974190317031a397a387a8b4b384a47381737563b6439143327173414031
private theorem box27679_13_gram27_checked : box27679_13_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram27_run (by decide +kernel)

def box27679_13_gram25 : Tree 12 := .split 5 0xa387a897987197417341 3 4 (119067225993534) box27679_13_gram26 box27679_13_gram27
private theorem box27679_13_gram25_checked : box27679_13_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram25_run box27679_13_gram25_left_eq box27679_13_gram25_right_eq box27679_13_gram26_checked box27679_13_gram27_checked

def box27679_13_gram21 : Tree 12 := .split 4 0x9143904380434031 1 7 (-88366808158273) box27679_13_gram22 box27679_13_gram25
private theorem box27679_13_gram21_checked : box27679_13_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram21_run box27679_13_gram21_left_eq box27679_13_gram21_right_eq box27679_13_gram22_checked box27679_13_gram25_checked

def box27679_13_gram19 : Tree 12 := .split 1 0x7541 3 4 (111457536298099) box27679_13_gram20 box27679_13_gram21
private theorem box27679_13_gram19_checked : box27679_13_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram19_run box27679_13_gram19_left_eq box27679_13_gram19_right_eq box27679_13_gram20_checked box27679_13_gram21_checked

private theorem box27679_13_gram28_run : box27679_13_gram18_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram18_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram18_right

private def box27679_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram18_right 0 0 3 4 (111457536298099) false).map Grid.toRows)
private def box27679_13_gram28_left : Option (Grid 12) := box27679_13_gram28_leftRows.map Grid.ofRows
private theorem box27679_13_gram28_left_eq : splitChild? row27679Orientation.signs box27679_13_gram18_right 0 0 3 4 (111457536298099) false = box27679_13_gram28_left := by decide +kernel

private def box27679_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram18_right 0 0 3 4 (111457536298099) true).map Grid.toRows)
private def box27679_13_gram28_right : Option (Grid 12) := box27679_13_gram28_rightRows.map Grid.ofRows
private theorem box27679_13_gram28_right_eq : splitChild? row27679Orientation.signs box27679_13_gram18_right 0 0 3 4 (111457536298099) true = box27679_13_gram28_right := by decide +kernel

private def box27679_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram28_left.bind (run row27679Orientation.signs 32 0x548385bab5a984a7a895b593a9539853854395715471a4515341a490a098a387a187a395a0957385758398538543758154815081a97185baa8b7a187b596a865a065b5938543b7819571534185ba86b9a897a397b596a695b59385935493b193819375639843b6438643974195415341984086406094b364649354938653914390438043504375417341643154314031))).map Grid.toRows)
private def box27679_13_gram29_run0 : Option (Grid 12) := box27679_13_gram29_run0Rows.map Grid.ofRows
private theorem box27679_13_gram29_run0_eq : (box27679_13_gram28_left.bind (run row27679Orientation.signs 32 0x548385bab5a984a7a895b593a9539853854395715471a4515341a490a098a387a187a395a0957385758398538543758154815081a97185baa8b7a187b596a865a065b5938543b7819571534185ba86b9a897a397b596a695b59385935493b193819375639843b6438643974195415341984086406094b364649354938653914390438043504375417341643154314031)) = box27679_13_gram29_run0 := by decide +kernel

private def box27679_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram29_run0.bind (run row27679Orientation.signs 32 0x548385bab5a984a7a895b593a9539853854395715471a4515341a490a098a387a187a395a0957385758398538543758154815081a97185baa8b7a187b596a865a065b5938543b7819571534185ba86b9))).map Grid.toRows)
private def box27679_13_gram29_run32 : Option (Grid 12) := box27679_13_gram29_run32Rows.map Grid.ofRows
private theorem box27679_13_gram29_run32_eq : (box27679_13_gram29_run0.bind (run row27679Orientation.signs 32 0x548385bab5a984a7a895b593a9539853854395715471a4515341a490a098a387a187a395a0957385758398538543758154815081a97185baa8b7a187b596a865a065b5938543b7819571534185ba86b9)) = box27679_13_gram29_run32 := by decide +kernel

private def box27679_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram29_run32.bind (run row27679Orientation.signs 8 0x548385bab5a984a7a895b593a9539853))).map Grid.toRows)
private def box27679_13_gram29_run64 : Option (Grid 12) := box27679_13_gram29_run64Rows.map Grid.ofRows
private theorem box27679_13_gram29_run64_eq : (box27679_13_gram29_run32.bind (run row27679Orientation.signs 8 0x548385bab5a984a7a895b593a9539853)) = box27679_13_gram29_run64 := by decide +kernel

private theorem box27679_13_gram29_run : box27679_13_gram28_left.bind (run row27679Orientation.signs 72 0x548385bab5a984a7a895b593a9539853854395715471a4515341a490a098a387a187a395a0957385758398538543758154815081a97185baa8b7a187b596a865a065b5938543b7819571534185ba86b9a897a397b596a695b59385935493b193819375639843b6438643974195415341984086406094b364649354938653914390438043504375417341643154314031) = box27679_13_gram29_run64 :=
  run_from_eq row27679Orientation.signs 32 40 0x548385bab5a984a7a895b593a9539853854395715471a4515341a490a098a387a187a395a0957385758398538543758154815081a97185baa8b7a187b596a865a065b5938543b7819571534185ba86b9a897a397b596a695b59385935493b193819375639843b6438643974195415341984086406094b364649354938653914390438043504375417341643154314031 box27679_13_gram29_run0_eq (run_from_eq row27679Orientation.signs 32 8 0x548385bab5a984a7a895b593a9539853854395715471a4515341a490a098a387a187a395a0957385758398538543758154815081a97185baa8b7a187b596a865a065b5938543b7819571534185ba86b9 box27679_13_gram29_run32_eq (box27679_13_gram29_run64_eq))

def box27679_13_gram29 : Tree 12 := .close 72 0x548385bab5a984a7a895b593a9539853854395715471a4515341a490a098a387a187a395a0957385758398538543758154815081a97185baa8b7a187b596a865a065b5938543b7819571534185ba86b9a897a397b596a695b59385935493b193819375639843b6438643974195415341984086406094b364649354938653914390438043504375417341643154314031
private theorem box27679_13_gram29_checked : box27679_13_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram29_run (by decide +kernel)

private def box27679_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram28_right.bind (run row27679Orientation.signs 6 0xb193b3849143904350434031))).map Grid.toRows)
private def box27679_13_gram30_run0 : Option (Grid 12) := box27679_13_gram30_run0Rows.map Grid.ofRows
private theorem box27679_13_gram30_run0_eq : (box27679_13_gram28_right.bind (run row27679Orientation.signs 6 0xb193b3849143904350434031)) = box27679_13_gram30_run0 := by decide +kernel

private theorem box27679_13_gram30_run : box27679_13_gram28_right.bind (run row27679Orientation.signs 6 0xb193b3849143904350434031) = box27679_13_gram30_run0 :=
  box27679_13_gram30_run0_eq

private def box27679_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram30_run0 0 0 1 7 (-71028374999432) false).map Grid.toRows)
private def box27679_13_gram30_left : Option (Grid 12) := box27679_13_gram30_leftRows.map Grid.ofRows
private theorem box27679_13_gram30_left_eq : splitChild? row27679Orientation.signs box27679_13_gram30_run0 0 0 1 7 (-71028374999432) false = box27679_13_gram30_left := by decide +kernel

private def box27679_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram30_run0 0 0 1 7 (-71028374999432) true).map Grid.toRows)
private def box27679_13_gram30_right : Option (Grid 12) := box27679_13_gram30_rightRows.map Grid.ofRows
private theorem box27679_13_gram30_right_eq : splitChild? row27679Orientation.signs box27679_13_gram30_run0 0 0 1 7 (-71028374999432) true = box27679_13_gram30_right := by decide +kernel

private def box27679_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram30_left.bind (run row27679Orientation.signs 8 0xa8b7a097a387b7817031b78397417341))).map Grid.toRows)
private def box27679_13_gram31_run0 : Option (Grid 12) := box27679_13_gram31_run0Rows.map Grid.ofRows
private theorem box27679_13_gram31_run0_eq : (box27679_13_gram30_left.bind (run row27679Orientation.signs 8 0xa8b7a097a387b7817031b78397417341)) = box27679_13_gram31_run0 := by decide +kernel

private theorem box27679_13_gram31_run : box27679_13_gram30_left.bind (run row27679Orientation.signs 8 0xa8b7a097a387b7817031b78397417341) = box27679_13_gram31_run0 :=
  box27679_13_gram31_run0_eq

private def box27679_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram31_run0 0 0 3 4 (119067225993534) false).map Grid.toRows)
private def box27679_13_gram31_left : Option (Grid 12) := box27679_13_gram31_leftRows.map Grid.ofRows
private theorem box27679_13_gram31_left_eq : splitChild? row27679Orientation.signs box27679_13_gram31_run0 0 0 3 4 (119067225993534) false = box27679_13_gram31_left := by decide +kernel

private def box27679_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram31_run0 0 0 3 4 (119067225993534) true).map Grid.toRows)
private def box27679_13_gram31_right : Option (Grid 12) := box27679_13_gram31_rightRows.map Grid.ofRows
private theorem box27679_13_gram31_right_eq : splitChild? row27679Orientation.signs box27679_13_gram31_run0 0 0 3 4 (119067225993534) true = box27679_13_gram31_right := by decide +kernel

private def box27679_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram31_left.bind (run row27679Orientation.signs 32 0x86216180218082708260864086b97054819398539843804360727062768175815481538160815081957184718051705185ba86b9b5a9b59761a5a69575a3b593a1938193a95398438043b781a871957184715341a897a387a187a395a175a8b475a3b1938193a9737563a4539843b643549198719571847197415341a397a3876094b36464935493a4738173914375417341643154314031))).map Grid.toRows)
private def box27679_13_gram32_run0 : Option (Grid 12) := box27679_13_gram32_run0Rows.map Grid.ofRows
private theorem box27679_13_gram32_run0_eq : (box27679_13_gram31_left.bind (run row27679Orientation.signs 32 0x86216180218082708260864086b97054819398539843804360727062768175815481538160815081957184718051705185ba86b9b5a9b59761a5a69575a3b593a1938193a95398438043b781a871957184715341a897a387a187a395a175a8b475a3b1938193a9737563a4539843b643549198719571847197415341a397a3876094b36464935493a4738173914375417341643154314031)) = box27679_13_gram32_run0 := by decide +kernel

private def box27679_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram32_run0.bind (run row27679Orientation.signs 32 0x86216180218082708260864086b97054819398539843804360727062768175815481538160815081957184718051705185ba86b9b5a9b59761a5a69575a3b593a1938193a95398438043b781a871957184715341a897a387))).map Grid.toRows)
private def box27679_13_gram32_run32 : Option (Grid 12) := box27679_13_gram32_run32Rows.map Grid.ofRows
private theorem box27679_13_gram32_run32_eq : (box27679_13_gram32_run0.bind (run row27679Orientation.signs 32 0x86216180218082708260864086b97054819398539843804360727062768175815481538160815081957184718051705185ba86b9b5a9b59761a5a69575a3b593a1938193a95398438043b781a871957184715341a897a387)) = box27679_13_gram32_run32 := by decide +kernel

private def box27679_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram32_run32.bind (run row27679Orientation.signs 12 0x86216180218082708260864086b970548193985398438043))).map Grid.toRows)
private def box27679_13_gram32_run64 : Option (Grid 12) := box27679_13_gram32_run64Rows.map Grid.ofRows
private theorem box27679_13_gram32_run64_eq : (box27679_13_gram32_run32.bind (run row27679Orientation.signs 12 0x86216180218082708260864086b970548193985398438043)) = box27679_13_gram32_run64 := by decide +kernel

private theorem box27679_13_gram32_run : box27679_13_gram31_left.bind (run row27679Orientation.signs 76 0x86216180218082708260864086b97054819398539843804360727062768175815481538160815081957184718051705185ba86b9b5a9b59761a5a69575a3b593a1938193a95398438043b781a871957184715341a897a387a187a395a175a8b475a3b1938193a9737563a4539843b643549198719571847197415341a397a3876094b36464935493a4738173914375417341643154314031) = box27679_13_gram32_run64 :=
  run_from_eq row27679Orientation.signs 32 44 0x86216180218082708260864086b97054819398539843804360727062768175815481538160815081957184718051705185ba86b9b5a9b59761a5a69575a3b593a1938193a95398438043b781a871957184715341a897a387a187a395a175a8b475a3b1938193a9737563a4539843b643549198719571847197415341a397a3876094b36464935493a4738173914375417341643154314031 box27679_13_gram32_run0_eq (run_from_eq row27679Orientation.signs 32 12 0x86216180218082708260864086b97054819398539843804360727062768175815481538160815081957184718051705185ba86b9b5a9b59761a5a69575a3b593a1938193a95398438043b781a871957184715341a897a387 box27679_13_gram32_run32_eq (box27679_13_gram32_run64_eq))

def box27679_13_gram32 : Tree 12 := .close 76 0x86216180218082708260864086b97054819398539843804360727062768175815481538160815081957184718051705185ba86b9b5a9b59761a5a69575a3b593a1938193a95398438043b781a871957184715341a897a387a187a395a175a8b475a3b1938193a9737563a4539843b643549198719571847197415341a397a3876094b36464935493a4738173914375417341643154314031
private theorem box27679_13_gram32_checked : box27679_13_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram32_run (by decide +kernel)

private def box27679_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram31_right.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471a4517051a490b5a984a7a187a395a09575a3a1938193a073a953a6539843b781a9718471a4515341a490a387a187a087a395b18481939843a87184715471a840a397a197a187a695a095a07475a3b193a1938193a9739873a07350919871957197417031a490a397a387a087b384a47381738073914390438043734170414031))).map Grid.toRows)
private def box27679_13_gram33_run0 : Option (Grid 12) := box27679_13_gram33_run0Rows.map Grid.ofRows
private theorem box27679_13_gram33_run0_eq : (box27679_13_gram31_right.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471a4517051a490b5a984a7a187a395a09575a3a1938193a073a953a6539843b781a9718471a4515341a490a387a187a087a395b18481939843a87184715471a840a397a197a187a695a095a07475a3b193a1938193a9739873a07350919871957197417031a490a397a387a087b384a47381738073914390438043734170414031)) = box27679_13_gram33_run0 := by decide +kernel

private def box27679_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram33_run0.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471a4517051a490b5a984a7a187a395a09575a3a1938193a073a953a6539843b781a9718471a4515341a490a387a187a087a395b18481939843a87184715471a840))).map Grid.toRows)
private def box27679_13_gram33_run32 : Option (Grid 12) := box27679_13_gram33_run32Rows.map Grid.ofRows
private theorem box27679_13_gram33_run32_eq : (box27679_13_gram33_run0.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471a4517051a490b5a984a7a187a395a09575a3a1938193a073a953a6539843b781a9718471a4515341a490a387a187a087a395b18481939843a87184715471a840)) = box27679_13_gram33_run32 := by decide +kernel

private def box27679_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram33_run32.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471))).map Grid.toRows)
private def box27679_13_gram33_run64 : Option (Grid 12) := box27679_13_gram33_run64Rows.map Grid.ofRows
private theorem box27679_13_gram33_run64_eq : (box27679_13_gram33_run32.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471)) = box27679_13_gram33_run64 := by decide +kernel

private def box27679_13_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram33_run64.bind (run row27679Orientation.signs 18 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051))).map Grid.toRows)
private def box27679_13_gram33_run96 : Option (Grid 12) := box27679_13_gram33_run96Rows.map Grid.ofRows
private theorem box27679_13_gram33_run96_eq : (box27679_13_gram33_run64.bind (run row27679Orientation.signs 18 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051)) = box27679_13_gram33_run96 := by decide +kernel

private theorem box27679_13_gram33_run : box27679_13_gram31_right.bind (run row27679Orientation.signs 114 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471a4517051a490b5a984a7a187a395a09575a3a1938193a073a953a6539843b781a9718471a4515341a490a387a187a087a395b18481939843a87184715471a840a397a197a187a695a095a07475a3b193a1938193a9739873a07350919871957197417031a490a397a387a087b384a47381738073914390438043734170414031) = box27679_13_gram33_run96 :=
  run_from_eq row27679Orientation.signs 32 82 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471a4517051a490b5a984a7a187a395a09575a3a1938193a073a953a6539843b781a9718471a4515341a490a387a187a087a395b18481939843a87184715471a840a397a197a187a695a095a07475a3b193a1938193a9739873a07350919871957197417031a490a397a387a087b384a47381738073914390438043734170414031 box27679_13_gram33_run0_eq (run_from_eq row27679Orientation.signs 32 50 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471a4517051a490b5a984a7a187a395a09575a3a1938193a073a953a6539843b781a9718471a4515341a490a387a187a087a395b18481939843a87184715471a840 box27679_13_gram33_run32_eq (run_from_eq row27679Orientation.signs 32 18 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471 box27679_13_gram33_run64_eq (box27679_13_gram33_run96_eq)))

def box27679_13_gram33 : Tree 12 := .close 114 0x10636072768160817051618086b963b9b384819398539843b64380436072768175818051705185ba86b984a7b3a561a5b584b38475a3819398539843b6435081a8718571a4515341a49085ba84a7a187a0878695a1938193a87398438043b57185715471a4517051a490b5a984a7a187a395a09575a3a1938193a073a953a6539843b781a9718471a4515341a490a387a187a087a395b18481939843a87184715471a840a397a197a187a695a095a07475a3b193a1938193a9739873a07350919871957197417031a490a397a387a087b384a47381738073914390438043734170414031
private theorem box27679_13_gram33_checked : box27679_13_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram33_run (by decide +kernel)

def box27679_13_gram31 : Tree 12 := .split 8 0xa8b7a097a387b7817031b78397417341 3 4 (119067225993534) box27679_13_gram32 box27679_13_gram33
private theorem box27679_13_gram31_checked : box27679_13_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram31_run box27679_13_gram31_left_eq box27679_13_gram31_right_eq box27679_13_gram32_checked box27679_13_gram33_checked

private def box27679_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram30_right.bind (run row27679Orientation.signs 20 0xa095a17575a3a971a051a387a187a0877031a8b7a397a17580737563b7819571b741974173417041))).map Grid.toRows)
private def box27679_13_gram34_run0 : Option (Grid 12) := box27679_13_gram34_run0Rows.map Grid.ofRows
private theorem box27679_13_gram34_run0_eq : (box27679_13_gram30_right.bind (run row27679Orientation.signs 20 0xa095a17575a3a971a051a387a187a0877031a8b7a397a17580737563b7819571b741974173417041)) = box27679_13_gram34_run0 := by decide +kernel

private theorem box27679_13_gram34_run : box27679_13_gram30_right.bind (run row27679Orientation.signs 20 0xa095a17575a3a971a051a387a187a0877031a8b7a397a17580737563b7819571b741974173417041) = box27679_13_gram34_run0 :=
  box27679_13_gram34_run0_eq

private def box27679_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram34_run0 0 0 3 4 (119067225993534) false).map Grid.toRows)
private def box27679_13_gram34_left : Option (Grid 12) := box27679_13_gram34_leftRows.map Grid.ofRows
private theorem box27679_13_gram34_left_eq : splitChild? row27679Orientation.signs box27679_13_gram34_run0 0 0 3 4 (119067225993534) false = box27679_13_gram34_left := by decide +kernel

private def box27679_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram34_run0 0 0 3 4 (119067225993534) true).map Grid.toRows)
private def box27679_13_gram34_right : Option (Grid 12) := box27679_13_gram34_rightRows.map Grid.ofRows
private theorem box27679_13_gram34_right_eq : splitChild? row27679Orientation.signs box27679_13_gram34_run0 0 0 3 4 (119067225993534) true = box27679_13_gram34_right := by decide +kernel

private def box27679_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram34_left.bind (run row27679Orientation.signs 32 0x7062768160818671705186b961a576a375a3a193819398539843804385ba84a7a387a187b596a695a395b5938193a973a4539843b643a8719871957197415341a490a840a397a197a387a187a087a095a8b46094b364a9738173914390438043a471547173417041643154314031a490))).map Grid.toRows)
private def box27679_13_gram35_run0 : Option (Grid 12) := box27679_13_gram35_run0Rows.map Grid.ofRows
private theorem box27679_13_gram35_run0_eq : (box27679_13_gram34_left.bind (run row27679Orientation.signs 32 0x7062768160818671705186b961a576a375a3a193819398539843804385ba84a7a387a187b596a695a395b5938193a973a4539843b643a8719871957197415341a490a840a397a197a387a187a087a095a8b46094b364a9738173914390438043a471547173417041643154314031a490)) = box27679_13_gram35_run0 := by decide +kernel

private def box27679_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram35_run0.bind (run row27679Orientation.signs 24 0x7062768160818671705186b961a576a375a3a193819398539843804385ba84a7a387a187b596a695a395b5938193a973))).map Grid.toRows)
private def box27679_13_gram35_run32 : Option (Grid 12) := box27679_13_gram35_run32Rows.map Grid.ofRows
private theorem box27679_13_gram35_run32_eq : (box27679_13_gram35_run0.bind (run row27679Orientation.signs 24 0x7062768160818671705186b961a576a375a3a193819398539843804385ba84a7a387a187b596a695a395b5938193a973)) = box27679_13_gram35_run32 := by decide +kernel

private theorem box27679_13_gram35_run : box27679_13_gram34_left.bind (run row27679Orientation.signs 56 0x7062768160818671705186b961a576a375a3a193819398539843804385ba84a7a387a187b596a695a395b5938193a973a4539843b643a8719871957197415341a490a840a397a197a387a187a087a095a8b46094b364a9738173914390438043a471547173417041643154314031a490) = box27679_13_gram35_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x7062768160818671705186b961a576a375a3a193819398539843804385ba84a7a387a187b596a695a395b5938193a973a4539843b643a8719871957197415341a490a840a397a197a387a187a087a095a8b46094b364a9738173914390438043a471547173417041643154314031a490 box27679_13_gram35_run0_eq (box27679_13_gram35_run32_eq)

def box27679_13_gram35 : Tree 12 := .close 56 0x7062768160818671705186b961a576a375a3a193819398539843804385ba84a7a387a187b596a695a395b5938193a973a4539843b643a8719871957197415341a490a840a397a197a387a187a087a095a8b46094b364a9738173914390438043a471547173417041643154314031a490
private theorem box27679_13_gram35_checked : box27679_13_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram35_run (by decide +kernel)

private def box27679_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram34_right.bind (run row27679Orientation.signs 32 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a58695b384b084a174a1938193b083a8739843b571a4717051a490b5a984a7a395a09575a3a193a953a653a043b781a871a471a490a387a187a895a695a395a095a174b1938193a9738573b643a0436043987195718571a4719741a49085baa397a387a187a087b38475a3b5936493817380739843914390438043734170414031))).map Grid.toRows)
private def box27679_13_gram36_run0 : Option (Grid 12) := box27679_13_gram36_run0Rows.map Grid.ofRows
private theorem box27679_13_gram36_run0_eq : (box27679_13_gram34_right.bind (run row27679Orientation.signs 32 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a58695b384b084a174a1938193b083a8739843b571a4717051a490b5a984a7a395a09575a3a193a953a653a043b781a871a471a490a387a187a895a695a395a095a174b1938193a9738573b643a0436043987195718571a4719741a49085baa397a387a187a087b38475a3b5936493817380739843914390438043734170414031)) = box27679_13_gram36_run0 := by decide +kernel

private def box27679_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram36_run0.bind (run row27679Orientation.signs 32 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a58695b384b084a174a1938193b083a8739843b571a4717051a490b5a984a7a395a09575a3a193a953a653a043b781a871a471a490a387a187a895a695a395a095))).map Grid.toRows)
private def box27679_13_gram36_run32 : Option (Grid 12) := box27679_13_gram36_run32Rows.map Grid.ofRows
private theorem box27679_13_gram36_run32_eq : (box27679_13_gram36_run0.bind (run row27679Orientation.signs 32 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a58695b384b084a174a1938193b083a8739843b571a4717051a490b5a984a7a395a09575a3a193a953a653a043b781a871a471a490a387a187a895a695a395a095)) = box27679_13_gram36_run32 := by decide +kernel

private def box27679_13_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram36_run32.bind (run row27679Orientation.signs 25 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a5))).map Grid.toRows)
private def box27679_13_gram36_run64 : Option (Grid 12) := box27679_13_gram36_run64Rows.map Grid.ofRows
private theorem box27679_13_gram36_run64_eq : (box27679_13_gram36_run32.bind (run row27679Orientation.signs 25 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a5)) = box27679_13_gram36_run64 := by decide +kernel

private theorem box27679_13_gram36_run : box27679_13_gram34_right.bind (run row27679Orientation.signs 89 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a58695b384b084a174a1938193b083a8739843b571a4717051a490b5a984a7a395a09575a3a193a953a653a043b781a871a471a490a387a187a895a695a395a095a174b1938193a9738573b643a0436043987195718571a4719741a49085baa397a387a187a087b38475a3b5936493817380739843914390438043734170414031) = box27679_13_gram36_run64 :=
  run_from_eq row27679Orientation.signs 32 57 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a58695b384b084a174a1938193b083a8739843b571a4717051a490b5a984a7a395a09575a3a193a953a653a043b781a871a471a490a387a187a895a695a395a095a174b1938193a9738573b643a0436043987195718571a4719741a49085baa397a387a187a087b38475a3b5936493817380739843914390438043734170414031 box27679_13_gram36_run0_eq (run_from_eq row27679Orientation.signs 32 25 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a58695b384b084a174a1938193b083a8739843b571a4717051a490b5a984a7a395a09575a3a193a953a653a043b781a871a471a490a387a187a895a695a395a095 box27679_13_gram36_run32_eq (box27679_13_gram36_run64_eq))

def box27679_13_gram36 : Tree 12 := .close 89 0xb096b06460727681648160817051b64086b961a5b084b064819398539843b643804360727681758185ba86b984a7a18761a58695b384b084a174a1938193b083a8739843b571a4717051a490b5a984a7a395a09575a3a193a953a653a043b781a871a471a490a387a187a895a695a395a095a174b1938193a9738573b643a0436043987195718571a4719741a49085baa397a387a187a087b38475a3b5936493817380739843914390438043734170414031
private theorem box27679_13_gram36_checked : box27679_13_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram36_run (by decide +kernel)

def box27679_13_gram34 : Tree 12 := .split 20 0xa095a17575a3a971a051a387a187a0877031a8b7a397a17580737563b7819571b741974173417041 3 4 (119067225993534) box27679_13_gram35 box27679_13_gram36
private theorem box27679_13_gram34_checked : box27679_13_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram34_run box27679_13_gram34_left_eq box27679_13_gram34_right_eq box27679_13_gram35_checked box27679_13_gram36_checked

def box27679_13_gram30 : Tree 12 := .split 6 0xb193b3849143904350434031 1 7 (-71028374999432) box27679_13_gram31 box27679_13_gram34
private theorem box27679_13_gram30_checked : box27679_13_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram30_run box27679_13_gram30_left_eq box27679_13_gram30_right_eq box27679_13_gram31_checked box27679_13_gram34_checked

def box27679_13_gram28 : Tree 12 := .split 0 0x0 3 4 (111457536298099) box27679_13_gram29 box27679_13_gram30
private theorem box27679_13_gram28_checked : box27679_13_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram28_run box27679_13_gram28_left_eq box27679_13_gram28_right_eq box27679_13_gram29_checked box27679_13_gram30_checked

def box27679_13_gram18 : Tree 12 := .split 0 0x0 1 7 (-79697591578852) box27679_13_gram19 box27679_13_gram28
private theorem box27679_13_gram18_checked : box27679_13_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram18_run box27679_13_gram18_left_eq box27679_13_gram18_right_eq box27679_13_gram19_checked box27679_13_gram28_checked

def box27679_13_gram16 : Tree 12 := .split 0 0x0 3 4 (96238156907229) box27679_13_gram17 box27679_13_gram18
theorem box27679_13_gram16_checked : box27679_13_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram16_run box27679_13_gram16_left_eq box27679_13_gram16_right_eq box27679_13_gram17_checked box27679_13_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
