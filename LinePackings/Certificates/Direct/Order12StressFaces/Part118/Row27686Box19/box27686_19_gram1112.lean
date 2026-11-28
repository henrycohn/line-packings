module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1111_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_19_gram1112_run0 : Option (Grid 12) := box27686_19_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1112_run0_eq : (box27686_19_gram1111_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_19_gram1112_run0 := by decide +kernel

private theorem box27686_19_gram1112_run : box27686_19_gram1111_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_19_gram1112_run0 :=
  box27686_19_gram1112_run0_eq

private def box27686_19_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1112_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram1112_left : Option (Grid 12) := box27686_19_gram1112_leftRows.map Grid.ofRows
private theorem box27686_19_gram1112_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1112_run0 0 0 3 7 (29065400273049) false = box27686_19_gram1112_left := by decide +kernel

private def box27686_19_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1112_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram1112_right : Option (Grid 12) := box27686_19_gram1112_rightRows.map Grid.ofRows
private theorem box27686_19_gram1112_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1112_run0 0 0 3 7 (29065400273049) true = box27686_19_gram1112_right := by decide +kernel

private theorem box27686_19_gram1113_run : box27686_19_gram1112_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1112_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1112_left

private def box27686_19_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1112_left 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1113_left : Option (Grid 12) := box27686_19_gram1113_leftRows.map Grid.ofRows
private theorem box27686_19_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1112_left 0 0 1 7 (-81242858479229) false = box27686_19_gram1113_left := by decide +kernel

private def box27686_19_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1112_left 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1113_right : Option (Grid 12) := box27686_19_gram1113_rightRows.map Grid.ofRows
private theorem box27686_19_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1112_left 0 0 1 7 (-81242858479229) true = box27686_19_gram1113_right := by decide +kernel

private def box27686_19_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1113_left.bind (run row27686Orientation.signs 21 0x8471817387418173874184718493987398719740914087a3a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram1114_run0 : Option (Grid 12) := box27686_19_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1114_run0_eq : (box27686_19_gram1113_left.bind (run row27686Orientation.signs 21 0x8471817387418173874184718493987398719740914087a3a3419731403132709143a471a37143717031)) = box27686_19_gram1114_run0 := by decide +kernel

private theorem box27686_19_gram1114_run : box27686_19_gram1113_left.bind (run row27686Orientation.signs 21 0x8471817387418173874184718493987398719740914087a3a3419731403132709143a471a37143717031) = box27686_19_gram1114_run0 :=
  box27686_19_gram1114_run0_eq

private def box27686_19_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1114_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1114_left : Option (Grid 12) := box27686_19_gram1114_leftRows.map Grid.ofRows
private theorem box27686_19_gram1114_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1114_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1114_left := by decide +kernel

private def box27686_19_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1114_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1114_right : Option (Grid 12) := box27686_19_gram1114_rightRows.map Grid.ofRows
private theorem box27686_19_gram1114_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1114_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1114_right := by decide +kernel

private def box27686_19_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1114_left.bind (run row27686Orientation.signs 17 0xa983a341a490a940431040a890a480a4a094a983a073807387a1a471a3718741a341))).map Grid.toRows)
private def box27686_19_gram1115_run0 : Option (Grid 12) := box27686_19_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1115_run0_eq : (box27686_19_gram1114_left.bind (run row27686Orientation.signs 17 0xa983a341a490a940431040a890a480a4a094a983a073807387a1a471a3718741a341)) = box27686_19_gram1115_run0 := by decide +kernel

private theorem box27686_19_gram1115_run : box27686_19_gram1114_left.bind (run row27686Orientation.signs 17 0xa983a341a490a940431040a890a480a4a094a983a073807387a1a471a3718741a341) = box27686_19_gram1115_run0 :=
  box27686_19_gram1115_run0_eq

def box27686_19_gram1115 : Tree 12 := .close 17 0xa983a341a490a940431040a890a480a4a094a983a073807387a1a471a3718741a341
private theorem box27686_19_gram1115_checked : box27686_19_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1114_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1115_run (by decide +kernel)

private def box27686_19_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1114_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b1939783987381738741a94097409140b39887a390a39873a273527381735371a341a94087a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_19_gram1116_run0 : Option (Grid 12) := box27686_19_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1116_run0_eq : (box27686_19_gram1114_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b1939783987381738741a94097409140b39887a390a39873a273527381735371a341a94087a3a983a07375a1a471a341)) = box27686_19_gram1116_run0 := by decide +kernel

private def box27686_19_gram1116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1116_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573))).map Grid.toRows)
private def box27686_19_gram1116_run32 : Option (Grid 12) := box27686_19_gram1116_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1116_run32_eq : (box27686_19_gram1116_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573)) = box27686_19_gram1116_run32 := by decide +kernel

private theorem box27686_19_gram1116_run : box27686_19_gram1114_right.bind (run row27686Orientation.signs 35 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b1939783987381738741a94097409140b39887a390a39873a273527381735371a341a94087a3a983a07375a1a471a341) = box27686_19_gram1116_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b1939783987381738741a94097409140b39887a390a39873a273527381735371a341a94087a3a983a07375a1a471a341 box27686_19_gram1116_run0_eq (box27686_19_gram1116_run32_eq)

def box27686_19_gram1116 : Tree 12 := .close 35 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b1939783987381738741a94097409140b39887a390a39873a273527381735371a341a94087a3a983a07375a1a471a341
private theorem box27686_19_gram1116_checked : box27686_19_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1114_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1116_run (by decide +kernel)

def box27686_19_gram1114 : Tree 12 := .split 21 0x8471817387418173874184718493987398719740914087a3a3419731403132709143a471a37143717031 1 10 (127148088925996) box27686_19_gram1115 box27686_19_gram1116
private theorem box27686_19_gram1114_checked : box27686_19_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1113_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1114_run box27686_19_gram1114_left_eq box27686_19_gram1114_right_eq box27686_19_gram1115_checked box27686_19_gram1116_checked

private def box27686_19_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1113_right.bind (run row27686Orientation.signs 18 0x84939871a940914087a32173a0736372a3419731403132709143a471a371537143717031))).map Grid.toRows)
private def box27686_19_gram1117_run0 : Option (Grid 12) := box27686_19_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1117_run0_eq : (box27686_19_gram1113_right.bind (run row27686Orientation.signs 18 0x84939871a940914087a32173a0736372a3419731403132709143a471a371537143717031)) = box27686_19_gram1117_run0 := by decide +kernel

private theorem box27686_19_gram1117_run : box27686_19_gram1113_right.bind (run row27686Orientation.signs 18 0x84939871a940914087a32173a0736372a3419731403132709143a471a371537143717031) = box27686_19_gram1117_run0 :=
  box27686_19_gram1117_run0_eq

private def box27686_19_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1117_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1117_left : Option (Grid 12) := box27686_19_gram1117_leftRows.map Grid.ofRows
private theorem box27686_19_gram1117_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1117_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1117_left := by decide +kernel

private def box27686_19_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1117_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1117_right : Option (Grid 12) := box27686_19_gram1117_rightRows.map Grid.ofRows
private theorem box27686_19_gram1117_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1117_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1117_right := by decide +kernel

private def box27686_19_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1117_left.bind (run row27686Orientation.signs 32 0xa693a653a3826372769196817681826186213270a940974086b963b996b8b39861a5917498a396a390a397838273917381732173a07363529671a051705187415031a62186213270a94063b8b39861a5917498a387a390a38493a98397839873a273827352738173a073a65376536352537170519741a341a9409840914084a7a67587a390a380a3a9835273a073507387a175a1a471a371a341))).map Grid.toRows)
private def box27686_19_gram1118_run0 : Option (Grid 12) := box27686_19_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1118_run0_eq : (box27686_19_gram1117_left.bind (run row27686Orientation.signs 32 0xa693a653a3826372769196817681826186213270a940974086b963b996b8b39861a5917498a396a390a397838273917381732173a07363529671a051705187415031a62186213270a94063b8b39861a5917498a387a390a38493a98397839873a273827352738173a073a65376536352537170519741a341a9409840914084a7a67587a390a380a3a9835273a073507387a175a1a471a371a341)) = box27686_19_gram1118_run0 := by decide +kernel

private def box27686_19_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1118_run0.bind (run row27686Orientation.signs 32 0xa693a653a3826372769196817681826186213270a940974086b963b996b8b39861a5917498a396a390a397838273917381732173a07363529671a051705187415031a62186213270a94063b8b39861a5917498a387a390a38493))).map Grid.toRows)
private def box27686_19_gram1118_run32 : Option (Grid 12) := box27686_19_gram1118_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1118_run32_eq : (box27686_19_gram1118_run0.bind (run row27686Orientation.signs 32 0xa693a653a3826372769196817681826186213270a940974086b963b996b8b39861a5917498a396a390a397838273917381732173a07363529671a051705187415031a62186213270a94063b8b39861a5917498a387a390a38493)) = box27686_19_gram1118_run32 := by decide +kernel

private def box27686_19_gram1118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1118_run32.bind (run row27686Orientation.signs 13 0xa693a653a3826372769196817681826186213270a940974086b9))).map Grid.toRows)
private def box27686_19_gram1118_run64 : Option (Grid 12) := box27686_19_gram1118_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1118_run64_eq : (box27686_19_gram1118_run32.bind (run row27686Orientation.signs 13 0xa693a653a3826372769196817681826186213270a940974086b9)) = box27686_19_gram1118_run64 := by decide +kernel

private theorem box27686_19_gram1118_run : box27686_19_gram1117_left.bind (run row27686Orientation.signs 77 0xa693a653a3826372769196817681826186213270a940974086b963b996b8b39861a5917498a396a390a397838273917381732173a07363529671a051705187415031a62186213270a94063b8b39861a5917498a387a390a38493a98397839873a273827352738173a073a65376536352537170519741a341a9409840914084a7a67587a390a380a3a9835273a073507387a175a1a471a371a341) = box27686_19_gram1118_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xa693a653a3826372769196817681826186213270a940974086b963b996b8b39861a5917498a396a390a397838273917381732173a07363529671a051705187415031a62186213270a94063b8b39861a5917498a387a390a38493a98397839873a273827352738173a073a65376536352537170519741a341a9409840914084a7a67587a390a380a3a9835273a073507387a175a1a471a371a341 box27686_19_gram1118_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xa693a653a3826372769196817681826186213270a940974086b963b996b8b39861a5917498a396a390a397838273917381732173a07363529671a051705187415031a62186213270a94063b8b39861a5917498a387a390a38493 box27686_19_gram1118_run32_eq (box27686_19_gram1118_run64_eq))

def box27686_19_gram1118 : Tree 12 := .close 77 0xa693a653a3826372769196817681826186213270a940974086b963b996b8b39861a5917498a396a390a397838273917381732173a07363529671a051705187415031a62186213270a94063b8b39861a5917498a387a390a38493a98397839873a273827352738173a073a65376536352537170519741a341a9409840914084a7a67587a390a380a3a9835273a073507387a175a1a471a371a341
private theorem box27686_19_gram1118_checked : box27686_19_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1117_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1118_run (by decide +kernel)

private def box27686_19_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1117_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a59671a6218621762186b996b861a576929671a621862192a098409740914096b861a590a38273817384718741a6218621a940984061a590a397838273817380738471a05187415031a621a94061a587a392a382a38493a983a27382738173a0735073a65376536352847153719741a341984084a787a380a35273a073807387a175a1a471a341))).map Grid.toRows)
private def box27686_19_gram1119_run0 : Option (Grid 12) := box27686_19_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1119_run0_eq : (box27686_19_gram1117_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a59671a6218621762186b996b861a576929671a621862192a098409740914096b861a590a38273817384718741a6218621a940984061a590a397838273817380738471a05187415031a621a94061a587a392a382a38493a983a27382738173a0735073a65376536352847153719741a341984084a787a380a35273a073807387a175a1a471a341)) = box27686_19_gram1119_run0 := by decide +kernel

private def box27686_19_gram1119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1119_run0.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a59671a6218621762186b996b861a576929671a621862192a098409740914096b861a590a38273817384718741a6218621a940984061a590a397838273817380738471a0518741))).map Grid.toRows)
private def box27686_19_gram1119_run32 : Option (Grid 12) := box27686_19_gram1119_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1119_run32_eq : (box27686_19_gram1119_run0.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a59671a6218621762186b996b861a576929671a621862192a098409740914096b861a590a38273817384718741a6218621a940984061a590a397838273817380738471a0518741)) = box27686_19_gram1119_run32 := by decide +kernel

private def box27686_19_gram1119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1119_run32.bind (run row27686Orientation.signs 9 0x8162826186b996b898b661a59671a6218621))).map Grid.toRows)
private def box27686_19_gram1119_run64 : Option (Grid 12) := box27686_19_gram1119_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1119_run64_eq : (box27686_19_gram1119_run32.bind (run row27686Orientation.signs 9 0x8162826186b996b898b661a59671a6218621)) = box27686_19_gram1119_run64 := by decide +kernel

private theorem box27686_19_gram1119_run : box27686_19_gram1117_right.bind (run row27686Orientation.signs 73 0x8162826186b996b898b661a59671a6218621762186b996b861a576929671a621862192a098409740914096b861a590a38273817384718741a6218621a940984061a590a397838273817380738471a05187415031a621a94061a587a392a382a38493a983a27382738173a0735073a65376536352847153719741a341984084a787a380a35273a073807387a175a1a471a341) = box27686_19_gram1119_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x8162826186b996b898b661a59671a6218621762186b996b861a576929671a621862192a098409740914096b861a590a38273817384718741a6218621a940984061a590a397838273817380738471a05187415031a621a94061a587a392a382a38493a983a27382738173a0735073a65376536352847153719741a341984084a787a380a35273a073807387a175a1a471a341 box27686_19_gram1119_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x8162826186b996b898b661a59671a6218621762186b996b861a576929671a621862192a098409740914096b861a590a38273817384718741a6218621a940984061a590a397838273817380738471a0518741 box27686_19_gram1119_run32_eq (box27686_19_gram1119_run64_eq))

def box27686_19_gram1119 : Tree 12 := .close 73 0x8162826186b996b898b661a59671a6218621762186b996b861a576929671a621862192a098409740914096b861a590a38273817384718741a6218621a940984061a590a397838273817380738471a05187415031a621a94061a587a392a382a38493a983a27382738173a0735073a65376536352847153719741a341984084a787a380a35273a073807387a175a1a471a341
private theorem box27686_19_gram1119_checked : box27686_19_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1117_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1119_run (by decide +kernel)

def box27686_19_gram1117 : Tree 12 := .split 18 0x84939871a940914087a32173a0736372a3419731403132709143a471a371537143717031 1 10 (127148088925996) box27686_19_gram1118 box27686_19_gram1119
private theorem box27686_19_gram1117_checked : box27686_19_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1113_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1117_run box27686_19_gram1117_left_eq box27686_19_gram1117_right_eq box27686_19_gram1118_checked box27686_19_gram1119_checked

def box27686_19_gram1113 : Tree 12 := .split 0 0x0 1 7 (-81242858479229) box27686_19_gram1114 box27686_19_gram1117
private theorem box27686_19_gram1113_checked : box27686_19_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1112_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1113_run box27686_19_gram1113_left_eq box27686_19_gram1113_right_eq box27686_19_gram1114_checked box27686_19_gram1117_checked

private theorem box27686_19_gram1120_run : box27686_19_gram1112_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1112_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1112_right

private def box27686_19_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1112_right 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1120_left : Option (Grid 12) := box27686_19_gram1120_leftRows.map Grid.ofRows
private theorem box27686_19_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1112_right 0 0 1 7 (-81242858479229) false = box27686_19_gram1120_left := by decide +kernel

private def box27686_19_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1112_right 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1120_right : Option (Grid 12) := box27686_19_gram1120_rightRows.map Grid.ofRows
private theorem box27686_19_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1112_right 0 0 1 7 (-81242858479229) true = box27686_19_gram1120_right := by decide +kernel

private def box27686_19_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1120_left.bind (run row27686Orientation.signs 18 0x84938193987398719740914097a387a3a34140313270a940a0739143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram1121_run0 : Option (Grid 12) := box27686_19_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1121_run0_eq : (box27686_19_gram1120_left.bind (run row27686Orientation.signs 18 0x84938193987398719740914097a387a3a34140313270a940a0739143a471a37143717031)) = box27686_19_gram1121_run0 := by decide +kernel

private theorem box27686_19_gram1121_run : box27686_19_gram1120_left.bind (run row27686Orientation.signs 18 0x84938193987398719740914097a387a3a34140313270a940a0739143a471a37143717031) = box27686_19_gram1121_run0 :=
  box27686_19_gram1121_run0_eq

private def box27686_19_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1121_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1121_left : Option (Grid 12) := box27686_19_gram1121_leftRows.map Grid.ofRows
private theorem box27686_19_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1121_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1121_left := by decide +kernel

private def box27686_19_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1121_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1121_right : Option (Grid 12) := box27686_19_gram1121_rightRows.map Grid.ofRows
private theorem box27686_19_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1121_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1121_right := by decide +kernel

private def box27686_19_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1121_left.bind (run row27686Orientation.signs 8 0xa094a084a983a073807387a1a471a371))).map Grid.toRows)
private def box27686_19_gram1122_run0 : Option (Grid 12) := box27686_19_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1122_run0_eq : (box27686_19_gram1121_left.bind (run row27686Orientation.signs 8 0xa094a084a983a073807387a1a471a371)) = box27686_19_gram1122_run0 := by decide +kernel

private theorem box27686_19_gram1122_run : box27686_19_gram1121_left.bind (run row27686Orientation.signs 8 0xa094a084a983a073807387a1a471a371) = box27686_19_gram1122_run0 :=
  box27686_19_gram1122_run0_eq

def box27686_19_gram1122 : Tree 12 := .close 8 0xa094a084a983a073807387a1a471a371
private theorem box27686_19_gram1122_checked : box27686_19_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1121_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1122_run (by decide +kernel)

private def box27686_19_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1121_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b193a9839783a940b39887a35273a07375a1a471a341))).map Grid.toRows)
private def box27686_19_gram1123_run0 : Option (Grid 12) := box27686_19_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1123_run0_eq : (box27686_19_gram1121_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b193a9839783a940b39887a35273a07375a1a471a341)) = box27686_19_gram1123_run0 := by decide +kernel

private theorem box27686_19_gram1123_run : box27686_19_gram1121_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b193a9839783a940b39887a35273a07375a1a471a341) = box27686_19_gram1123_run0 :=
  box27686_19_gram1123_run0_eq

def box27686_19_gram1123 : Tree 12 := .close 23 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b193a9839783a940b39887a35273a07375a1a471a341
private theorem box27686_19_gram1123_checked : box27686_19_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1121_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1123_run (by decide +kernel)

def box27686_19_gram1121 : Tree 12 := .split 18 0x84938193987398719740914097a387a3a34140313270a940a0739143a471a37143717031 1 10 (127148088925996) box27686_19_gram1122 box27686_19_gram1123
private theorem box27686_19_gram1121_checked : box27686_19_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1120_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1121_run box27686_19_gram1121_left_eq box27686_19_gram1121_right_eq box27686_19_gram1122_checked box27686_19_gram1123_checked

private def box27686_19_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1120_right.bind (run row27686Orientation.signs 17 0x849398719740914087a321736372a3419731403132709143a471a371537143717031))).map Grid.toRows)
private def box27686_19_gram1124_run0 : Option (Grid 12) := box27686_19_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1124_run0_eq : (box27686_19_gram1120_right.bind (run row27686Orientation.signs 17 0x849398719740914087a321736372a3419731403132709143a471a371537143717031)) = box27686_19_gram1124_run0 := by decide +kernel

private theorem box27686_19_gram1124_run : box27686_19_gram1120_right.bind (run row27686Orientation.signs 17 0x849398719740914087a321736372a3419731403132709143a471a371537143717031) = box27686_19_gram1124_run0 :=
  box27686_19_gram1124_run0_eq

private def box27686_19_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1124_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1124_left : Option (Grid 12) := box27686_19_gram1124_leftRows.map Grid.ofRows
private theorem box27686_19_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1124_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1124_left := by decide +kernel

private def box27686_19_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1124_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1124_right : Option (Grid 12) := box27686_19_gram1124_rightRows.map Grid.ofRows
private theorem box27686_19_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1124_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1124_right := by decide +kernel

private def box27686_19_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1124_left.bind (run row27686Orientation.signs 32 0xa965957496a3a69397839562635287a196713270a940974063b996b898a392a38193a27352739173a0517051504190315031862192a0a940b39861a5917498a390a38193a983978398738273a073a65376536352547153718741a341a940984084a787a35273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1125_run0 : Option (Grid 12) := box27686_19_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1125_run0_eq : (box27686_19_gram1124_left.bind (run row27686Orientation.signs 32 0xa965957496a3a69397839562635287a196713270a940974063b996b898a392a38193a27352739173a0517051504190315031862192a0a940b39861a5917498a390a38193a983978398738273a073a65376536352547153718741a341a940984084a787a35273a073807387a175a1a471a371)) = box27686_19_gram1125_run0 := by decide +kernel

private def box27686_19_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1125_run0.bind (run row27686Orientation.signs 25 0xa965957496a3a69397839562635287a196713270a940974063b996b898a392a38193a27352739173a0517051504190315031))).map Grid.toRows)
private def box27686_19_gram1125_run32 : Option (Grid 12) := box27686_19_gram1125_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1125_run32_eq : (box27686_19_gram1125_run0.bind (run row27686Orientation.signs 25 0xa965957496a3a69397839562635287a196713270a940974063b996b898a392a38193a27352739173a0517051504190315031)) = box27686_19_gram1125_run32 := by decide +kernel

private theorem box27686_19_gram1125_run : box27686_19_gram1124_left.bind (run row27686Orientation.signs 57 0xa965957496a3a69397839562635287a196713270a940974063b996b898a392a38193a27352739173a0517051504190315031862192a0a940b39861a5917498a390a38193a983978398738273a073a65376536352547153718741a341a940984084a787a35273a073807387a175a1a471a371) = box27686_19_gram1125_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa965957496a3a69397839562635287a196713270a940974063b996b898a392a38193a27352739173a0517051504190315031862192a0a940b39861a5917498a390a38193a983978398738273a073a65376536352547153718741a341a940984084a787a35273a073807387a175a1a471a371 box27686_19_gram1125_run0_eq (box27686_19_gram1125_run32_eq)

def box27686_19_gram1125 : Tree 12 := .close 57 0xa965957496a3a69397839562635287a196713270a940974063b996b898a392a38193a27352739173a0517051504190315031862192a0a940b39861a5917498a390a38193a983978398738273a073a65376536352547153718741a341a940984084a787a35273a073807387a175a1a471a371
private theorem box27686_19_gram1125_checked : box27686_19_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1124_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1125_run (by decide +kernel)

private def box27686_19_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1124_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762198409740914086b996b861a590a38193827380737692967184718741a6218621a940984061a590a38273817380737692967184718741a62192a0a9409740914061a581738471a05187415031a62161a587a392a390a384938193a98397839873a2735073a6537653635284715371a341a940984084a787a35273a073807375a1a471a341))).map Grid.toRows)
private def box27686_19_gram1126_run0 : Option (Grid 12) := box27686_19_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1126_run0_eq : (box27686_19_gram1124_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762198409740914086b996b861a590a38193827380737692967184718741a6218621a940984061a590a38273817380737692967184718741a62192a0a9409740914061a581738471a05187415031a62161a587a392a390a384938193a98397839873a2735073a6537653635284715371a341a940984084a787a35273a073807375a1a471a341)) = box27686_19_gram1126_run0 := by decide +kernel

private def box27686_19_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1126_run0.bind (run row27686Orientation.signs 32 0x409898b6967184718621762198409740914086b996b861a590a38193827380737692967184718741a6218621a940984061a590a38273817380737692967184718741a62192a0a9409740914061a58173))).map Grid.toRows)
private def box27686_19_gram1126_run32 : Option (Grid 12) := box27686_19_gram1126_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1126_run32_eq : (box27686_19_gram1126_run0.bind (run row27686Orientation.signs 32 0x409898b6967184718621762198409740914086b996b861a590a38193827380737692967184718741a6218621a940984061a590a38273817380737692967184718741a62192a0a9409740914061a58173)) = box27686_19_gram1126_run32 := by decide +kernel

private def box27686_19_gram1126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1126_run32.bind (run row27686Orientation.signs 8 0x409898b6967184718621762198409740))).map Grid.toRows)
private def box27686_19_gram1126_run64 : Option (Grid 12) := box27686_19_gram1126_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1126_run64_eq : (box27686_19_gram1126_run32.bind (run row27686Orientation.signs 8 0x409898b6967184718621762198409740)) = box27686_19_gram1126_run64 := by decide +kernel

private theorem box27686_19_gram1126_run : box27686_19_gram1124_right.bind (run row27686Orientation.signs 72 0x409898b6967184718621762198409740914086b996b861a590a38193827380737692967184718741a6218621a940984061a590a38273817380737692967184718741a62192a0a9409740914061a581738471a05187415031a62161a587a392a390a384938193a98397839873a2735073a6537653635284715371a341a940984084a787a35273a073807375a1a471a341) = box27686_19_gram1126_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x409898b6967184718621762198409740914086b996b861a590a38193827380737692967184718741a6218621a940984061a590a38273817380737692967184718741a62192a0a9409740914061a581738471a05187415031a62161a587a392a390a384938193a98397839873a2735073a6537653635284715371a341a940984084a787a35273a073807375a1a471a341 box27686_19_gram1126_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x409898b6967184718621762198409740914086b996b861a590a38193827380737692967184718741a6218621a940984061a590a38273817380737692967184718741a62192a0a9409740914061a58173 box27686_19_gram1126_run32_eq (box27686_19_gram1126_run64_eq))

def box27686_19_gram1126 : Tree 12 := .close 72 0x409898b6967184718621762198409740914086b996b861a590a38193827380737692967184718741a6218621a940984061a590a38273817380737692967184718741a62192a0a9409740914061a581738471a05187415031a62161a587a392a390a384938193a98397839873a2735073a6537653635284715371a341a940984084a787a35273a073807375a1a471a341
private theorem box27686_19_gram1126_checked : box27686_19_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1124_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1126_run (by decide +kernel)

def box27686_19_gram1124 : Tree 12 := .split 17 0x849398719740914087a321736372a3419731403132709143a471a371537143717031 1 10 (127148088925996) box27686_19_gram1125 box27686_19_gram1126
private theorem box27686_19_gram1124_checked : box27686_19_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1120_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1124_run box27686_19_gram1124_left_eq box27686_19_gram1124_right_eq box27686_19_gram1125_checked box27686_19_gram1126_checked

def box27686_19_gram1120 : Tree 12 := .split 0 0x0 1 7 (-81242858479229) box27686_19_gram1121 box27686_19_gram1124
private theorem box27686_19_gram1120_checked : box27686_19_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1112_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1120_run box27686_19_gram1120_left_eq box27686_19_gram1120_right_eq box27686_19_gram1121_checked box27686_19_gram1124_checked

def box27686_19_gram1112 : Tree 12 := .split 2 0x75a1a941 3 7 (29065400273049) box27686_19_gram1113 box27686_19_gram1120
theorem box27686_19_gram1112_checked : box27686_19_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1111_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1112_run box27686_19_gram1112_left_eq box27686_19_gram1112_right_eq box27686_19_gram1113_checked box27686_19_gram1120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
