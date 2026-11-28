module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram911_right.bind (run row27686Orientation.signs 3 0x75a1a941a341))).map Grid.toRows)
private def box27686_15_gram925_run0 : Option (Grid 12) := box27686_15_gram925_run0Rows.map Grid.ofRows
private theorem box27686_15_gram925_run0_eq : (box27686_15_gram911_right.bind (run row27686Orientation.signs 3 0x75a1a941a341)) = box27686_15_gram925_run0 := by decide +kernel

private theorem box27686_15_gram925_run : box27686_15_gram911_right.bind (run row27686Orientation.signs 3 0x75a1a941a341) = box27686_15_gram925_run0 :=
  box27686_15_gram925_run0_eq

private def box27686_15_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram925_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram925_left : Option (Grid 12) := box27686_15_gram925_leftRows.map Grid.ofRows
private theorem box27686_15_gram925_left_eq : splitChild? row27686Orientation.signs box27686_15_gram925_run0 0 0 3 7 (27468391284405) false = box27686_15_gram925_left := by decide +kernel

private def box27686_15_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram925_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram925_right : Option (Grid 12) := box27686_15_gram925_rightRows.map Grid.ofRows
private theorem box27686_15_gram925_right_eq : splitChild? row27686Orientation.signs box27686_15_gram925_run0 0 0 3 7 (27468391284405) true = box27686_15_gram925_right := by decide +kernel

private theorem box27686_15_gram926_run : box27686_15_gram925_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram925_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram925_left

private def box27686_15_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram925_left 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram926_left : Option (Grid 12) := box27686_15_gram926_leftRows.map Grid.ofRows
private theorem box27686_15_gram926_left_eq : splitChild? row27686Orientation.signs box27686_15_gram925_left 0 0 1 7 (-79518198899638) false = box27686_15_gram926_left := by decide +kernel

private def box27686_15_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram925_left 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram926_right : Option (Grid 12) := box27686_15_gram926_rightRows.map Grid.ofRows
private theorem box27686_15_gram926_right_eq : splitChild? row27686Orientation.signs box27686_15_gram925_left 0 0 1 7 (-79518198899638) true = box27686_15_gram926_right := by decide +kernel

private def box27686_15_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram926_left.bind (run row27686Orientation.signs 13 0x87a321735073637297315031403132709143a471537143717031))).map Grid.toRows)
private def box27686_15_gram927_run0 : Option (Grid 12) := box27686_15_gram927_run0Rows.map Grid.ofRows
private theorem box27686_15_gram927_run0_eq : (box27686_15_gram926_left.bind (run row27686Orientation.signs 13 0x87a321735073637297315031403132709143a471537143717031)) = box27686_15_gram927_run0 := by decide +kernel

private theorem box27686_15_gram927_run : box27686_15_gram926_left.bind (run row27686Orientation.signs 13 0x87a321735073637297315031403132709143a471537143717031) = box27686_15_gram927_run0 :=
  box27686_15_gram927_run0_eq

private def box27686_15_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram927_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram927_left : Option (Grid 12) := box27686_15_gram927_leftRows.map Grid.ofRows
private theorem box27686_15_gram927_left_eq : splitChild? row27686Orientation.signs box27686_15_gram927_run0 0 0 1 10 (148913746987458) false = box27686_15_gram927_left := by decide +kernel

private def box27686_15_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram927_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram927_right : Option (Grid 12) := box27686_15_gram927_rightRows.map Grid.ofRows
private theorem box27686_15_gram927_right_eq : splitChild? row27686Orientation.signs box27686_15_gram927_run0 0 0 1 10 (148913746987458) true = box27686_15_gram927_right := by decide +kernel

private def box27686_15_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram927_left.bind (run row27686Orientation.signs 19 0x974090a3a983a940984090a3a07380738471a341a94084a7a67587a375a1a471a371a051a341))).map Grid.toRows)
private def box27686_15_gram928_run0 : Option (Grid 12) := box27686_15_gram928_run0Rows.map Grid.ofRows
private theorem box27686_15_gram928_run0_eq : (box27686_15_gram927_left.bind (run row27686Orientation.signs 19 0x974090a3a983a940984090a3a07380738471a341a94084a7a67587a375a1a471a371a051a341)) = box27686_15_gram928_run0 := by decide +kernel

private theorem box27686_15_gram928_run : box27686_15_gram927_left.bind (run row27686Orientation.signs 19 0x974090a3a983a940984090a3a07380738471a341a94084a7a67587a375a1a471a371a051a341) = box27686_15_gram928_run0 :=
  box27686_15_gram928_run0_eq

private def box27686_15_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram928_run0 0 0 3 7 (21492558647419) false).map Grid.toRows)
private def box27686_15_gram928_left : Option (Grid 12) := box27686_15_gram928_leftRows.map Grid.ofRows
private theorem box27686_15_gram928_left_eq : splitChild? row27686Orientation.signs box27686_15_gram928_run0 0 0 3 7 (21492558647419) false = box27686_15_gram928_left := by decide +kernel

private def box27686_15_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram928_run0 0 0 3 7 (21492558647419) true).map Grid.toRows)
private def box27686_15_gram928_right : Option (Grid 12) := box27686_15_gram928_rightRows.map Grid.ofRows
private theorem box27686_15_gram928_right_eq : splitChild? row27686Orientation.signs box27686_15_gram928_run0 0 0 3 7 (21492558647419) true = box27686_15_gram928_right := by decide +kernel

private def box27686_15_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram928_left.bind (run row27686Orientation.signs 32 0x63a9a9b896b863b898b696a5ba659873b573b7929562635296719571a621862192a0a94097409140b39861a5b79487a392a390a3a98397839873a2738273527381732173a073a653769296726352a34140313270a940974087a392a390a38793a983a2735273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram929_run0 : Option (Grid 12) := box27686_15_gram929_run0Rows.map Grid.ofRows
private theorem box27686_15_gram929_run0_eq : (box27686_15_gram928_left.bind (run row27686Orientation.signs 32 0x63a9a9b896b863b898b696a5ba659873b573b7929562635296719571a621862192a0a94097409140b39861a5b79487a392a390a3a98397839873a2738273527381732173a073a653769296726352a34140313270a940974087a392a390a38793a983a2735273a0739143a3715371437170313270)) = box27686_15_gram929_run0 := by decide +kernel

private def box27686_15_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram929_run0.bind (run row27686Orientation.signs 26 0x63a9a9b896b863b898b696a5ba659873b573b7929562635296719571a621862192a0a94097409140b39861a5b79487a392a390a3))).map Grid.toRows)
private def box27686_15_gram929_run32 : Option (Grid 12) := box27686_15_gram929_run32Rows.map Grid.ofRows
private theorem box27686_15_gram929_run32_eq : (box27686_15_gram929_run0.bind (run row27686Orientation.signs 26 0x63a9a9b896b863b898b696a5ba659873b573b7929562635296719571a621862192a0a94097409140b39861a5b79487a392a390a3)) = box27686_15_gram929_run32 := by decide +kernel

private theorem box27686_15_gram929_run : box27686_15_gram928_left.bind (run row27686Orientation.signs 58 0x63a9a9b896b863b898b696a5ba659873b573b7929562635296719571a621862192a0a94097409140b39861a5b79487a392a390a3a98397839873a2738273527381732173a073a653769296726352a34140313270a940974087a392a390a38793a983a2735273a0739143a3715371437170313270) = box27686_15_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63a9a9b896b863b898b696a5ba659873b573b7929562635296719571a621862192a0a94097409140b39861a5b79487a392a390a3a98397839873a2738273527381732173a073a653769296726352a34140313270a940974087a392a390a38793a983a2735273a0739143a3715371437170313270 box27686_15_gram929_run0_eq (box27686_15_gram929_run32_eq)

def box27686_15_gram929 : Tree 12 := .close 58 0x63a9a9b896b863b898b696a5ba659873b573b7929562635296719571a621862192a0a94097409140b39861a5b79487a392a390a3a98397839873a2738273527381732173a073a653769296726352a34140313270a940974087a392a390a38793a983a2735273a0739143a3715371437170313270
private theorem box27686_15_gram929_checked : box27686_15_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram928_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram929_run (by decide +kernel)

private def box27686_15_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram928_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a09740b398b79492a3a98397839873a2735273a07340313270974087a3a37143717031))).map Grid.toRows)
private def box27686_15_gram930_run0 : Option (Grid 12) := box27686_15_gram930_run0Rows.map Grid.ofRows
private theorem box27686_15_gram930_run0_eq : (box27686_15_gram928_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a09740b398b79492a3a98397839873a2735273a07340313270974087a3a37143717031)) = box27686_15_gram930_run0 := by decide +kernel

private theorem box27686_15_gram930_run : box27686_15_gram928_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a09740b398b79492a3a98397839873a2735273a07340313270974087a3a37143717031) = box27686_15_gram930_run0 :=
  box27686_15_gram930_run0_eq

def box27686_15_gram930 : Tree 12 := .close 22 0x52b6b2a3b573b79292a09740b398b79492a3a98397839873a2735273a07340313270974087a3a37143717031
private theorem box27686_15_gram930_checked : box27686_15_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram928_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram930_run (by decide +kernel)

def box27686_15_gram928 : Tree 12 := .split 19 0x974090a3a983a940984090a3a07380738471a341a94084a7a67587a375a1a471a371a051a341 3 7 (21492558647419) box27686_15_gram929 box27686_15_gram930
private theorem box27686_15_gram928_checked : box27686_15_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram927_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram928_run box27686_15_gram928_left_eq box27686_15_gram928_right_eq box27686_15_gram929_checked box27686_15_gram930_checked

private def box27686_15_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram927_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914086b961a590a39873827382a19671a651a621a94061a5217376a2a0515031a62132a098409740914061a587a390a38493a273a653635284715371a341a940984084a7a67587a35273a073807375a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram931_run0 : Option (Grid 12) := box27686_15_gram931_run0Rows.map Grid.ofRows
private theorem box27686_15_gram931_run0_eq : (box27686_15_gram927_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914086b961a590a39873827382a19671a651a621a94061a5217376a2a0515031a62132a098409740914061a587a390a38493a273a653635284715371a341a940984084a7a67587a35273a073807375a1a471a051a341)) = box27686_15_gram931_run0 := by decide +kernel

private def box27686_15_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram931_run0.bind (run row27686Orientation.signs 19 0x86b996b898b698739671862176219740914086b961a590a39873827382a19671a651a621a940))).map Grid.toRows)
private def box27686_15_gram931_run32 : Option (Grid 12) := box27686_15_gram931_run32Rows.map Grid.ofRows
private theorem box27686_15_gram931_run32_eq : (box27686_15_gram931_run0.bind (run row27686Orientation.signs 19 0x86b996b898b698739671862176219740914086b961a590a39873827382a19671a651a621a940)) = box27686_15_gram931_run32 := by decide +kernel

private theorem box27686_15_gram931_run : box27686_15_gram927_right.bind (run row27686Orientation.signs 51 0x86b996b898b698739671862176219740914086b961a590a39873827382a19671a651a621a94061a5217376a2a0515031a62132a098409740914061a587a390a38493a273a653635284715371a341a940984084a7a67587a35273a073807375a1a471a051a341) = box27686_15_gram931_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b698739671862176219740914086b961a590a39873827382a19671a651a621a94061a5217376a2a0515031a62132a098409740914061a587a390a38493a273a653635284715371a341a940984084a7a67587a35273a073807375a1a471a051a341 box27686_15_gram931_run0_eq (box27686_15_gram931_run32_eq)

def box27686_15_gram931 : Tree 12 := .close 51 0x86b996b898b698739671862176219740914086b961a590a39873827382a19671a651a621a94061a5217376a2a0515031a62132a098409740914061a587a390a38493a273a653635284715371a341a940984084a7a67587a35273a073807375a1a471a051a341
private theorem box27686_15_gram931_checked : box27686_15_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram927_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram931_run (by decide +kernel)

def box27686_15_gram927 : Tree 12 := .split 13 0x87a321735073637297315031403132709143a471537143717031 1 10 (148913746987458) box27686_15_gram928 box27686_15_gram931
private theorem box27686_15_gram927_checked : box27686_15_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram926_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram927_run box27686_15_gram927_left_eq box27686_15_gram927_right_eq box27686_15_gram928_checked box27686_15_gram931_checked

private def box27686_15_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram926_right.bind (run row27686Orientation.signs 32 0x61a55041a62161a58493a27321735471a621a9409840321061a5a2738073a653635284a787a375a352732173a07363725371a341503140313270914387a175a1a471537143717031))).map Grid.toRows)
private def box27686_15_gram932_run0 : Option (Grid 12) := box27686_15_gram932_run0Rows.map Grid.ofRows
private theorem box27686_15_gram932_run0_eq : (box27686_15_gram926_right.bind (run row27686Orientation.signs 32 0x61a55041a62161a58493a27321735471a621a9409840321061a5a2738073a653635284a787a375a352732173a07363725371a341503140313270914387a175a1a471537143717031)) = box27686_15_gram932_run0 := by decide +kernel

private def box27686_15_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram932_run0.bind (run row27686Orientation.signs 4 0x61a55041a62161a5))).map Grid.toRows)
private def box27686_15_gram932_run32 : Option (Grid 12) := box27686_15_gram932_run32Rows.map Grid.ofRows
private theorem box27686_15_gram932_run32_eq : (box27686_15_gram932_run0.bind (run row27686Orientation.signs 4 0x61a55041a62161a5)) = box27686_15_gram932_run32 := by decide +kernel

private theorem box27686_15_gram932_run : box27686_15_gram926_right.bind (run row27686Orientation.signs 36 0x61a55041a62161a58493a27321735471a621a9409840321061a5a2738073a653635284a787a375a352732173a07363725371a341503140313270914387a175a1a471537143717031) = box27686_15_gram932_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a55041a62161a58493a27321735471a621a9409840321061a5a2738073a653635284a787a375a352732173a07363725371a341503140313270914387a175a1a471537143717031 box27686_15_gram932_run0_eq (box27686_15_gram932_run32_eq)

private def box27686_15_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram932_run32 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram932_left : Option (Grid 12) := box27686_15_gram932_leftRows.map Grid.ofRows
private theorem box27686_15_gram932_left_eq : splitChild? row27686Orientation.signs box27686_15_gram932_run32 0 0 1 10 (148913746987458) false = box27686_15_gram932_left := by decide +kernel

private def box27686_15_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram932_run32 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram932_right : Option (Grid 12) := box27686_15_gram932_rightRows.map Grid.ofRows
private theorem box27686_15_gram932_right_eq : splitChild? row27686Orientation.signs box27686_15_gram932_run32 0 0 1 10 (148913746987458) true = box27686_15_gram932_right := by decide +kernel

private def box27686_15_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram932_left.bind (run row27686Orientation.signs 32 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a273827352732173967182619741a6218621762132a0a94098409740914086b961a590a38493a983a27382732173807382a1967184716451a05197415031a621762132a098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a390a3a2732173a0738073507387a175a1a471a371a051a341a6213210))).map Grid.toRows)
private def box27686_15_gram933_run0 : Option (Grid 12) := box27686_15_gram933_run0Rows.map Grid.ofRows
private theorem box27686_15_gram933_run0_eq : (box27686_15_gram932_left.bind (run row27686Orientation.signs 32 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a273827352732173967182619741a6218621762132a0a94098409740914086b961a590a38493a983a27382732173807382a1967184716451a05197415031a621762132a098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a390a3a2732173a0738073507387a175a1a471a371a051a341a6213210)) = box27686_15_gram933_run0 := by decide +kernel

private def box27686_15_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram933_run0.bind (run row27686Orientation.signs 32 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a273827352732173967182619741a6218621762132a0a94098409740914086b961a590a38493a983a27382732173807382a1967184716451a05197415031a621762132a098409740914061a5))).map Grid.toRows)
private def box27686_15_gram933_run32 : Option (Grid 12) := box27686_15_gram933_run32Rows.map Grid.ofRows
private theorem box27686_15_gram933_run32_eq : (box27686_15_gram933_run0.bind (run row27686Orientation.signs 32 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a273827352732173967182619741a6218621762132a0a94098409740914086b961a590a38493a983a27382732173807382a1967184716451a05197415031a621762132a098409740914061a5)) = box27686_15_gram933_run32 := by decide +kernel

private def box27686_15_gram933_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram933_run32.bind (run row27686Orientation.signs 29 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a27382735273217396718261))).map Grid.toRows)
private def box27686_15_gram933_run64 : Option (Grid 12) := box27686_15_gram933_run64Rows.map Grid.ofRows
private theorem box27686_15_gram933_run64_eq : (box27686_15_gram933_run32.bind (run row27686Orientation.signs 29 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a27382735273217396718261)) = box27686_15_gram933_run64 := by decide +kernel

private theorem box27686_15_gram933_run : box27686_15_gram932_left.bind (run row27686Orientation.signs 93 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a273827352732173967182619741a6218621762132a0a94098409740914086b961a590a38493a983a27382732173807382a1967184716451a05197415031a621762132a098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a390a3a2732173a0738073507387a175a1a471a371a051a341a6213210) = box27686_15_gram933_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a273827352732173967182619741a6218621762132a0a94098409740914086b961a590a38493a983a27382732173807382a1967184716451a05197415031a621762132a098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a390a3a2732173a0738073507387a175a1a471a371a051a341a6213210 box27686_15_gram933_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a273827352732173967182619741a6218621762132a0a94098409740914086b961a590a38493a983a27382732173807382a1967184716451a05197415031a621762132a098409740914061a5 box27686_15_gram933_run32_eq (box27686_15_gram933_run64_eq))

def box27686_15_gram933 : Tree 12 := .close 93 0x60416490619060a996b898b690a3a983a3826052967164718261a6218621762132a0984086b996b898b661a590a3a273827352732173967182619741a6218621762132a0a94098409740914086b961a590a38493a983a27382732173807382a1967184716451a05197415031a621762132a098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a390a3a2732173a0738073507387a175a1a471a371a051a341a6213210
private theorem box27686_15_gram933_checked : box27686_15_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram932_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram933_run (by decide +kernel)

private def box27686_15_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram932_right.bind (run row27686Orientation.signs 32 0x8693968363727691768198619740914086b996b898b661a596714031a6218621762198409740914043a761a597a387a390a38493a273827321738073914376a282a18471a051a3414031a62132a0a940984084a743a761a5a67587a390a380a3a2732173a073507387a175a1a471a051a341a6213210))).map Grid.toRows)
private def box27686_15_gram934_run0 : Option (Grid 12) := box27686_15_gram934_run0Rows.map Grid.ofRows
private theorem box27686_15_gram934_run0_eq : (box27686_15_gram932_right.bind (run row27686Orientation.signs 32 0x8693968363727691768198619740914086b996b898b661a596714031a6218621762198409740914043a761a597a387a390a38493a273827321738073914376a282a18471a051a3414031a62132a0a940984084a743a761a5a67587a390a380a3a2732173a073507387a175a1a471a051a341a6213210)) = box27686_15_gram934_run0 := by decide +kernel

private def box27686_15_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram934_run0.bind (run row27686Orientation.signs 27 0x8693968363727691768198619740914086b996b898b661a596714031a6218621762198409740914043a761a597a387a390a38493a273))).map Grid.toRows)
private def box27686_15_gram934_run32 : Option (Grid 12) := box27686_15_gram934_run32Rows.map Grid.ofRows
private theorem box27686_15_gram934_run32_eq : (box27686_15_gram934_run0.bind (run row27686Orientation.signs 27 0x8693968363727691768198619740914086b996b898b661a596714031a6218621762198409740914043a761a597a387a390a38493a273)) = box27686_15_gram934_run32 := by decide +kernel

private theorem box27686_15_gram934_run : box27686_15_gram932_right.bind (run row27686Orientation.signs 59 0x8693968363727691768198619740914086b996b898b661a596714031a6218621762198409740914043a761a597a387a390a38493a273827321738073914376a282a18471a051a3414031a62132a0a940984084a743a761a5a67587a390a380a3a2732173a073507387a175a1a471a051a341a6213210) = box27686_15_gram934_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x8693968363727691768198619740914086b996b898b661a596714031a6218621762198409740914043a761a597a387a390a38493a273827321738073914376a282a18471a051a3414031a62132a0a940984084a743a761a5a67587a390a380a3a2732173a073507387a175a1a471a051a341a6213210 box27686_15_gram934_run0_eq (box27686_15_gram934_run32_eq)

def box27686_15_gram934 : Tree 12 := .close 59 0x8693968363727691768198619740914086b996b898b661a596714031a6218621762198409740914043a761a597a387a390a38493a273827321738073914376a282a18471a051a3414031a62132a0a940984084a743a761a5a67587a390a380a3a2732173a073507387a175a1a471a051a341a6213210
private theorem box27686_15_gram934_checked : box27686_15_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram932_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram934_run (by decide +kernel)

def box27686_15_gram932 : Tree 12 := .split 36 0x61a55041a62161a58493a27321735471a621a9409840321061a5a2738073a653635284a787a375a352732173a07363725371a341503140313270914387a175a1a471537143717031 1 10 (148913746987458) box27686_15_gram933 box27686_15_gram934
private theorem box27686_15_gram932_checked : box27686_15_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram926_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram932_run box27686_15_gram932_left_eq box27686_15_gram932_right_eq box27686_15_gram933_checked box27686_15_gram934_checked

def box27686_15_gram926 : Tree 12 := .split 0 0x0 1 7 (-79518198899638) box27686_15_gram927 box27686_15_gram932
private theorem box27686_15_gram926_checked : box27686_15_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram925_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram926_run box27686_15_gram926_left_eq box27686_15_gram926_right_eq box27686_15_gram927_checked box27686_15_gram932_checked

private def box27686_15_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram925_right.bind (run row27686Orientation.signs 3 0x87a391434371))).map Grid.toRows)
private def box27686_15_gram935_run0 : Option (Grid 12) := box27686_15_gram935_run0Rows.map Grid.ofRows
private theorem box27686_15_gram935_run0_eq : (box27686_15_gram925_right.bind (run row27686Orientation.signs 3 0x87a391434371)) = box27686_15_gram935_run0 := by decide +kernel

private theorem box27686_15_gram935_run : box27686_15_gram925_right.bind (run row27686Orientation.signs 3 0x87a391434371) = box27686_15_gram935_run0 :=
  box27686_15_gram935_run0_eq

private def box27686_15_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram935_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram935_left : Option (Grid 12) := box27686_15_gram935_leftRows.map Grid.ofRows
private theorem box27686_15_gram935_left_eq : splitChild? row27686Orientation.signs box27686_15_gram935_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram935_left := by decide +kernel

private def box27686_15_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram935_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram935_right : Option (Grid 12) := box27686_15_gram935_rightRows.map Grid.ofRows
private theorem box27686_15_gram935_right_eq : splitChild? row27686Orientation.signs box27686_15_gram935_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram935_right := by decide +kernel

private def box27686_15_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram935_left.bind (run row27686Orientation.signs 24 0x84939840847184a787938493a9409840974084a787a38493a341403132709810a073807350739143a471437197317031))).map Grid.toRows)
private def box27686_15_gram936_run0 : Option (Grid 12) := box27686_15_gram936_run0Rows.map Grid.ofRows
private theorem box27686_15_gram936_run0_eq : (box27686_15_gram935_left.bind (run row27686Orientation.signs 24 0x84939840847184a787938493a9409840974084a787a38493a341403132709810a073807350739143a471437197317031)) = box27686_15_gram936_run0 := by decide +kernel

private theorem box27686_15_gram936_run : box27686_15_gram935_left.bind (run row27686Orientation.signs 24 0x84939840847184a787938493a9409840974084a787a38493a341403132709810a073807350739143a471437197317031) = box27686_15_gram936_run0 :=
  box27686_15_gram936_run0_eq

private def box27686_15_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram936_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram936_left : Option (Grid 12) := box27686_15_gram936_leftRows.map Grid.ofRows
private theorem box27686_15_gram936_left_eq : splitChild? row27686Orientation.signs box27686_15_gram936_run0 0 0 1 10 (148913746987458) false = box27686_15_gram936_left := by decide +kernel

private def box27686_15_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram936_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram936_right : Option (Grid 12) := box27686_15_gram936_rightRows.map Grid.ofRows
private theorem box27686_15_gram936_right_eq : splitChild? row27686Orientation.signs box27686_15_gram936_run0 0 0 1 10 (148913746987458) true = box27686_15_gram936_right := by decide +kernel

private def box27686_15_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram936_left.bind (run row27686Orientation.signs 32 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792b7a8b2a8b265b5738273ba92b792b265b573b792874192a0a9409740b398b26590a381939873b573b792847192a0a94097409140b398b26590a381939873b573b79292a0a94097409140b39890a39873a0515031a9409740b79497a387a392a390a3a983a2735273a0735371a341a94090a3a983a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_15_gram937_run0 : Option (Grid 12) := box27686_15_gram937_run0Rows.map Grid.ofRows
private theorem box27686_15_gram937_run0_eq : (box27686_15_gram936_left.bind (run row27686Orientation.signs 32 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792b7a8b2a8b265b5738273ba92b792b265b573b792874192a0a9409740b398b26590a381939873b573b792847192a0a94097409140b398b26590a381939873b573b79292a0a94097409140b39890a39873a0515031a9409740b79497a387a392a390a3a983a2735273a0735371a341a94090a3a983a07375a1a471a371a051a341)) = box27686_15_gram937_run0 := by decide +kernel

private def box27686_15_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram937_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792b7a8b2a8b265b5738273ba92b792b265b573b792874192a0a9409740b398b26590a381939873b573b792847192a0a94097409140b398b26590a381939873b573))).map Grid.toRows)
private def box27686_15_gram937_run32 : Option (Grid 12) := box27686_15_gram937_run32Rows.map Grid.ofRows
private theorem box27686_15_gram937_run32_eq : (box27686_15_gram937_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792b7a8b2a8b265b5738273ba92b792b265b573b792874192a0a9409740b398b26590a381939873b573b792847192a0a94097409140b398b26590a381939873b573)) = box27686_15_gram937_run32 := by decide +kernel

private def box27686_15_gram937_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram937_run32.bind (run row27686Orientation.signs 15 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792))).map Grid.toRows)
private def box27686_15_gram937_run64 : Option (Grid 12) := box27686_15_gram937_run64Rows.map Grid.ofRows
private theorem box27686_15_gram937_run64_eq : (box27686_15_gram937_run32.bind (run row27686Orientation.signs 15 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792)) = box27686_15_gram937_run64 := by decide +kernel

private theorem box27686_15_gram937_run : box27686_15_gram936_left.bind (run row27686Orientation.signs 79 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792b7a8b2a8b265b5738273ba92b792b265b573b792874192a0a9409740b398b26590a381939873b573b792847192a0a94097409140b398b26590a381939873b573b79292a0a94097409140b39890a39873a0515031a9409740b79497a387a392a390a3a983a2735273a0735371a341a94090a3a983a07375a1a471a371a051a341) = box27686_15_gram937_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792b7a8b2a8b265b5738273ba92b792b265b573b792874192a0a9409740b398b26590a381939873b573b792847192a0a94097409140b398b26590a381939873b573b79292a0a94097409140b39890a39873a0515031a9409740b79497a387a392a390a3a983a2735273a0735371a341a94090a3a983a07375a1a471a371a051a341 box27686_15_gram937_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792b7a8b2a8b265b5738273ba92b792b265b573b792874192a0a9409740b398b26590a381939873b573b792847192a0a94097409140b398b26590a381939873b573 box27686_15_gram937_run32_eq (box27686_15_gram937_run64_eq))

def box27686_15_gram937 : Tree 12 := .close 79 0xb265b273b753b5627532b7a8b2a8b39852b6b375b2659873b573ba92b792b7a8b2a8b265b5738273ba92b792b265b573b792874192a0a9409740b398b26590a381939873b573b792847192a0a94097409140b398b26590a381939873b573b79292a0a94097409140b39890a39873a0515031a9409740b79497a387a392a390a3a983a2735273a0735371a341a94090a3a983a07375a1a471a371a051a341
private theorem box27686_15_gram937_checked : box27686_15_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram936_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram937_run (by decide +kernel)

private def box27686_15_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram936_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a582a390a39873827321739671a651a621762132a0a940914061a576a2a62161a5a2732173a6536352a051503132a0a273527363725371a341a67587a375a1a471a051a341a041))).map Grid.toRows)
private def box27686_15_gram938_run0 : Option (Grid 12) := box27686_15_gram938_run0Rows.map Grid.ofRows
private theorem box27686_15_gram938_run0_eq : (box27686_15_gram936_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a582a390a39873827321739671a651a621762132a0a940914061a576a2a62161a5a2732173a6536352a051503132a0a273527363725371a341a67587a375a1a471a051a341a041)) = box27686_15_gram938_run0 := by decide +kernel

private def box27686_15_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram938_run0.bind (run row27686Orientation.signs 13 0x96b898b698739671862176219740914086b961a582a390a39873))).map Grid.toRows)
private def box27686_15_gram938_run32 : Option (Grid 12) := box27686_15_gram938_run32Rows.map Grid.ofRows
private theorem box27686_15_gram938_run32_eq : (box27686_15_gram938_run0.bind (run row27686Orientation.signs 13 0x96b898b698739671862176219740914086b961a582a390a39873)) = box27686_15_gram938_run32 := by decide +kernel

private theorem box27686_15_gram938_run : box27686_15_gram936_right.bind (run row27686Orientation.signs 45 0x96b898b698739671862176219740914086b961a582a390a39873827321739671a651a621762132a0a940914061a576a2a62161a5a2732173a6536352a051503132a0a273527363725371a341a67587a375a1a471a051a341a041) = box27686_15_gram938_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x96b898b698739671862176219740914086b961a582a390a39873827321739671a651a621762132a0a940914061a576a2a62161a5a2732173a6536352a051503132a0a273527363725371a341a67587a375a1a471a051a341a041 box27686_15_gram938_run0_eq (box27686_15_gram938_run32_eq)

def box27686_15_gram938 : Tree 12 := .close 45 0x96b898b698739671862176219740914086b961a582a390a39873827321739671a651a621762132a0a940914061a576a2a62161a5a2732173a6536352a051503132a0a273527363725371a341a67587a375a1a471a051a341a041
private theorem box27686_15_gram938_checked : box27686_15_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram936_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram938_run (by decide +kernel)

def box27686_15_gram936 : Tree 12 := .split 24 0x84939840847184a787938493a9409840974084a787a38493a341403132709810a073807350739143a471437197317031 1 10 (148913746987458) box27686_15_gram937 box27686_15_gram938
private theorem box27686_15_gram936_checked : box27686_15_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram935_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram936_run box27686_15_gram936_left_eq box27686_15_gram936_right_eq box27686_15_gram937_checked box27686_15_gram938_checked

private def box27686_15_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram935_right.bind (run row27686Orientation.signs 20 0x61a5a6536352a27352732173507363725371a3419731503140313270914375a1a471537143717031))).map Grid.toRows)
private def box27686_15_gram939_run0 : Option (Grid 12) := box27686_15_gram939_run0Rows.map Grid.ofRows
private theorem box27686_15_gram939_run0_eq : (box27686_15_gram935_right.bind (run row27686Orientation.signs 20 0x61a5a6536352a27352732173507363725371a3419731503140313270914375a1a471537143717031)) = box27686_15_gram939_run0 := by decide +kernel

private theorem box27686_15_gram939_run : box27686_15_gram935_right.bind (run row27686Orientation.signs 20 0x61a5a6536352a27352732173507363725371a3419731503140313270914375a1a471537143717031) = box27686_15_gram939_run0 :=
  box27686_15_gram939_run0_eq

private def box27686_15_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram939_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram939_left : Option (Grid 12) := box27686_15_gram939_leftRows.map Grid.ofRows
private theorem box27686_15_gram939_left_eq : splitChild? row27686Orientation.signs box27686_15_gram939_run0 0 0 1 10 (148913746987458) false = box27686_15_gram939_left := by decide +kernel

private def box27686_15_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram939_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram939_right : Option (Grid 12) := box27686_15_gram939_rightRows.map Grid.ofRows
private theorem box27686_15_gram939_right_eq : splitChild? row27686Orientation.signs box27686_15_gram939_run0 0 0 1 10 (148913746987458) true = box27686_15_gram939_right := by decide +kernel

private def box27686_15_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram939_left.bind (run row27686Orientation.signs 32 0x86919861862186b996b898b661a59873873296718261a621862186b961a5a2738273217396718261a6218621762132a09840974086b961a590a38493a983a27382739671a0515031a621a94098409740914061a590a38493a983807376a284715371a341a621a940984084a761a587a3a273a073807387a175a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_15_gram940_run0 : Option (Grid 12) := box27686_15_gram940_run0Rows.map Grid.ofRows
private theorem box27686_15_gram940_run0_eq : (box27686_15_gram939_left.bind (run row27686Orientation.signs 32 0x86919861862186b996b898b661a59873873296718261a621862186b961a5a2738273217396718261a6218621762132a09840974086b961a590a38493a983a27382739671a0515031a621a94098409740914061a590a38493a983807376a284715371a341a621a940984084a761a587a3a273a073807387a175a1a471a371a051a341a621)) = box27686_15_gram940_run0 := by decide +kernel

private def box27686_15_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram940_run0.bind (run row27686Orientation.signs 32 0x86919861862186b996b898b661a59873873296718261a621862186b961a5a2738273217396718261a6218621762132a09840974086b961a590a38493a983a27382739671))).map Grid.toRows)
private def box27686_15_gram940_run32 : Option (Grid 12) := box27686_15_gram940_run32Rows.map Grid.ofRows
private theorem box27686_15_gram940_run32_eq : (box27686_15_gram940_run0.bind (run row27686Orientation.signs 32 0x86919861862186b996b898b661a59873873296718261a621862186b961a5a2738273217396718261a6218621762132a09840974086b961a590a38493a983a27382739671)) = box27686_15_gram940_run32 := by decide +kernel

private def box27686_15_gram940_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram940_run32.bind (run row27686Orientation.signs 2 0x86919861))).map Grid.toRows)
private def box27686_15_gram940_run64 : Option (Grid 12) := box27686_15_gram940_run64Rows.map Grid.ofRows
private theorem box27686_15_gram940_run64_eq : (box27686_15_gram940_run32.bind (run row27686Orientation.signs 2 0x86919861)) = box27686_15_gram940_run64 := by decide +kernel

private theorem box27686_15_gram940_run : box27686_15_gram939_left.bind (run row27686Orientation.signs 66 0x86919861862186b996b898b661a59873873296718261a621862186b961a5a2738273217396718261a6218621762132a09840974086b961a590a38493a983a27382739671a0515031a621a94098409740914061a590a38493a983807376a284715371a341a621a940984084a761a587a3a273a073807387a175a1a471a371a051a341a621) = box27686_15_gram940_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x86919861862186b996b898b661a59873873296718261a621862186b961a5a2738273217396718261a6218621762132a09840974086b961a590a38493a983a27382739671a0515031a621a94098409740914061a590a38493a983807376a284715371a341a621a940984084a761a587a3a273a073807387a175a1a471a371a051a341a621 box27686_15_gram940_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x86919861862186b996b898b661a59873873296718261a621862186b961a5a2738273217396718261a6218621762132a09840974086b961a590a38493a983a27382739671 box27686_15_gram940_run32_eq (box27686_15_gram940_run64_eq))

def box27686_15_gram940 : Tree 12 := .close 66 0x86919861862186b996b898b661a59873873296718261a621862186b961a5a2738273217396718261a6218621762132a09840974086b961a590a38493a983a27382739671a0515031a621a94098409740914061a590a38493a983807376a284715371a341a621a940984084a761a587a3a273a073807387a175a1a471a371a051a341a621
private theorem box27686_15_gram940_checked : box27686_15_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram939_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram940_run (by decide +kernel)

private def box27686_15_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram939_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b961a598738273217382a19671a621762132a098409740914061a587a390a38493a27321738073914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a073a65387a175a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram941_run0 : Option (Grid 12) := box27686_15_gram941_run0Rows.map Grid.ofRows
private theorem box27686_15_gram941_run0_eq : (box27686_15_gram939_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b961a598738273217382a19671a621762132a098409740914061a587a390a38493a27321738073914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a073a65387a175a1a471a051a341)) = box27686_15_gram941_run0 := by decide +kernel

private def box27686_15_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram941_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b6967186217621632186b961a598738273217382a19671a621762132a0))).map Grid.toRows)
private def box27686_15_gram941_run32 : Option (Grid 12) := box27686_15_gram941_run32Rows.map Grid.ofRows
private theorem box27686_15_gram941_run32_eq : (box27686_15_gram941_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b6967186217621632186b961a598738273217382a19671a621762132a0)) = box27686_15_gram941_run32 := by decide +kernel

private theorem box27686_15_gram941_run : box27686_15_gram939_right.bind (run row27686Orientation.signs 49 0x63b8b39898b6967186217621632186b961a598738273217382a19671a621762132a098409740914061a587a390a38493a27321738073914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a073a65387a175a1a471a051a341) = box27686_15_gram941_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b8b39898b6967186217621632186b961a598738273217382a19671a621762132a098409740914061a587a390a38493a27321738073914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a073a65387a175a1a471a051a341 box27686_15_gram941_run0_eq (box27686_15_gram941_run32_eq)

def box27686_15_gram941 : Tree 12 := .close 49 0x63b8b39898b6967186217621632186b961a598738273217382a19671a621762132a098409740914061a587a390a38493a27321738073914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a073a65387a175a1a471a051a341
private theorem box27686_15_gram941_checked : box27686_15_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram939_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram941_run (by decide +kernel)

def box27686_15_gram939 : Tree 12 := .split 20 0x61a5a6536352a27352732173507363725371a3419731503140313270914375a1a471537143717031 1 10 (148913746987458) box27686_15_gram940 box27686_15_gram941
private theorem box27686_15_gram939_checked : box27686_15_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram935_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram939_run box27686_15_gram939_left_eq box27686_15_gram939_right_eq box27686_15_gram940_checked box27686_15_gram941_checked

def box27686_15_gram935 : Tree 12 := .split 3 0x87a391434371 1 7 (-79518198899638) box27686_15_gram936 box27686_15_gram939
private theorem box27686_15_gram935_checked : box27686_15_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram925_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram935_run box27686_15_gram935_left_eq box27686_15_gram935_right_eq box27686_15_gram936_checked box27686_15_gram939_checked

def box27686_15_gram925 : Tree 12 := .split 3 0x75a1a941a341 3 7 (27468391284405) box27686_15_gram926 box27686_15_gram935
theorem box27686_15_gram925_checked : box27686_15_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram911_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram925_run box27686_15_gram925_left_eq box27686_15_gram925_right_eq box27686_15_gram926_checked box27686_15_gram935_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
