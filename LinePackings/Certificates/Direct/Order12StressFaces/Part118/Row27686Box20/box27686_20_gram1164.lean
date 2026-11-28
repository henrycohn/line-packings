module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1163_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_20_gram1164_run0 : Option (Grid 12) := box27686_20_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1164_run0_eq : (box27686_20_gram1163_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_20_gram1164_run0 := by decide +kernel

private theorem box27686_20_gram1164_run : box27686_20_gram1163_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_20_gram1164_run0 :=
  box27686_20_gram1164_run0_eq

private def box27686_20_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1164_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram1164_left : Option (Grid 12) := box27686_20_gram1164_leftRows.map Grid.ofRows
private theorem box27686_20_gram1164_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1164_run0 0 0 3 7 (29467159600769) false = box27686_20_gram1164_left := by decide +kernel

private def box27686_20_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1164_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram1164_right : Option (Grid 12) := box27686_20_gram1164_rightRows.map Grid.ofRows
private theorem box27686_20_gram1164_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1164_run0 0 0 3 7 (29467159600769) true = box27686_20_gram1164_right := by decide +kernel

private theorem box27686_20_gram1165_run : box27686_20_gram1164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1164_left

private def box27686_20_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1164_left 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1165_left : Option (Grid 12) := box27686_20_gram1165_leftRows.map Grid.ofRows
private theorem box27686_20_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1164_left 0 0 1 7 (-81674856769581) false = box27686_20_gram1165_left := by decide +kernel

private def box27686_20_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1164_left 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1165_right : Option (Grid 12) := box27686_20_gram1165_rightRows.map Grid.ofRows
private theorem box27686_20_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1164_left 0 0 1 7 (-81674856769581) true = box27686_20_gram1165_right := by decide +kernel

private def box27686_20_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1165_left.bind (run row27686Orientation.signs 18 0x8493987387939871a9409740914087a3a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1166_run0 : Option (Grid 12) := box27686_20_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1166_run0_eq : (box27686_20_gram1165_left.bind (run row27686Orientation.signs 18 0x8493987387939871a9409740914087a3a073a3419731403132709143a471a37143717031)) = box27686_20_gram1166_run0 := by decide +kernel

private theorem box27686_20_gram1166_run : box27686_20_gram1165_left.bind (run row27686Orientation.signs 18 0x8493987387939871a9409740914087a3a073a3419731403132709143a471a37143717031) = box27686_20_gram1166_run0 :=
  box27686_20_gram1166_run0_eq

private def box27686_20_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1166_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1166_left : Option (Grid 12) := box27686_20_gram1166_leftRows.map Grid.ofRows
private theorem box27686_20_gram1166_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1166_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1166_left := by decide +kernel

private def box27686_20_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1166_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1166_right : Option (Grid 12) := box27686_20_gram1166_rightRows.map Grid.ofRows
private theorem box27686_20_gram1166_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1166_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1166_right := by decide +kernel

private def box27686_20_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1166_left.bind (run row27686Orientation.signs 27 0xa094a08490a3a983a073807380917051a341504184a0a49050a990a4a0949574917497a387a390a380a3a98375a154a1a471a371a341))).map Grid.toRows)
private def box27686_20_gram1167_run0 : Option (Grid 12) := box27686_20_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1167_run0_eq : (box27686_20_gram1166_left.bind (run row27686Orientation.signs 27 0xa094a08490a3a983a073807380917051a341504184a0a49050a990a4a0949574917497a387a390a380a3a98375a154a1a471a371a341)) = box27686_20_gram1167_run0 := by decide +kernel

private theorem box27686_20_gram1167_run : box27686_20_gram1166_left.bind (run row27686Orientation.signs 27 0xa094a08490a3a983a073807380917051a341504184a0a49050a990a4a0949574917497a387a390a380a3a98375a154a1a471a371a341) = box27686_20_gram1167_run0 :=
  box27686_20_gram1167_run0_eq

def box27686_20_gram1167 : Tree 12 := .close 27 0xa094a08490a3a983a073807380917051a341504184a0a49050a990a4a0949574917497a387a390a380a3a98375a154a1a471a371a341
private theorem box27686_20_gram1167_checked : box27686_20_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1166_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1167_run (by decide +kernel)

private def box27686_20_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1166_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b2a8b375b265b5738273b792ba328741b398b2659873b5738173b792874192a0a9409740b398b26590a39873b57381738741a9409740b398b79490a3b783978398738173a05187415031a9409740b39887a392a390a3a9839873a27352738173a0735073847153718741a341a94084a787a38173a07375a1a4718741a341))).map Grid.toRows)
private def box27686_20_gram1168_run0 : Option (Grid 12) := box27686_20_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1168_run0_eq : (box27686_20_gram1166_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b2a8b375b265b5738273b792ba328741b398b2659873b5738173b792874192a0a9409740b398b26590a39873b57381738741a9409740b398b79490a3b783978398738173a05187415031a9409740b39887a392a390a3a9839873a27352738173a0735073847153718741a341a94084a787a38173a07375a1a4718741a341)) = box27686_20_gram1168_run0 := by decide +kernel

private def box27686_20_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1168_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b2a8b375b265b5738273b792ba328741b398b2659873b5738173b792874192a0a9409740b398b26590a39873b57381738741a9409740b398b79490a3b783))).map Grid.toRows)
private def box27686_20_gram1168_run32 : Option (Grid 12) := box27686_20_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1168_run32_eq : (box27686_20_gram1168_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b2a8b375b265b5738273b792ba328741b398b2659873b5738173b792874192a0a9409740b398b26590a39873b57381738741a9409740b398b79490a3b783)) = box27686_20_gram1168_run32 := by decide +kernel

private def box27686_20_gram1168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1168_run32.bind (run row27686Orientation.signs 4 0x52b6b573b273b732))).map Grid.toRows)
private def box27686_20_gram1168_run64 : Option (Grid 12) := box27686_20_gram1168_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1168_run64_eq : (box27686_20_gram1168_run32.bind (run row27686Orientation.signs 4 0x52b6b573b273b732)) = box27686_20_gram1168_run64 := by decide +kernel

private theorem box27686_20_gram1168_run : box27686_20_gram1166_right.bind (run row27686Orientation.signs 68 0x52b6b573b273b732b7a8b2a8b375b265b5738273b792ba328741b398b2659873b5738173b792874192a0a9409740b398b26590a39873b57381738741a9409740b398b79490a3b783978398738173a05187415031a9409740b39887a392a390a3a9839873a27352738173a0735073847153718741a341a94084a787a38173a07375a1a4718741a341) = box27686_20_gram1168_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x52b6b573b273b732b7a8b2a8b375b265b5738273b792ba328741b398b2659873b5738173b792874192a0a9409740b398b26590a39873b57381738741a9409740b398b79490a3b783978398738173a05187415031a9409740b39887a392a390a3a9839873a27352738173a0735073847153718741a341a94084a787a38173a07375a1a4718741a341 box27686_20_gram1168_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x52b6b573b273b732b7a8b2a8b375b265b5738273b792ba328741b398b2659873b5738173b792874192a0a9409740b398b26590a39873b57381738741a9409740b398b79490a3b783 box27686_20_gram1168_run32_eq (box27686_20_gram1168_run64_eq))

def box27686_20_gram1168 : Tree 12 := .close 68 0x52b6b573b273b732b7a8b2a8b375b265b5738273b792ba328741b398b2659873b5738173b792874192a0a9409740b398b26590a39873b57381738741a9409740b398b79490a3b783978398738173a05187415031a9409740b39887a392a390a3a9839873a27352738173a0735073847153718741a341a94084a787a38173a07375a1a4718741a341
private theorem box27686_20_gram1168_checked : box27686_20_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1166_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1168_run (by decide +kernel)

def box27686_20_gram1166 : Tree 12 := .split 18 0x8493987387939871a9409740914087a3a073a3419731403132709143a471a37143717031 1 10 (127490167093844) box27686_20_gram1167 box27686_20_gram1168
private theorem box27686_20_gram1166_checked : box27686_20_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1165_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1166_run box27686_20_gram1166_left_eq box27686_20_gram1166_right_eq box27686_20_gram1167_checked box27686_20_gram1168_checked

private def box27686_20_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1165_right.bind (run row27686Orientation.signs 26 0x84939840843084938073987197415041914087a3217363725471a341503140313270a940a073914387a1a471a371537143717031))).map Grid.toRows)
private def box27686_20_gram1169_run0 : Option (Grid 12) := box27686_20_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1169_run0_eq : (box27686_20_gram1165_right.bind (run row27686Orientation.signs 26 0x84939840843084938073987197415041914087a3217363725471a341503140313270a940a073914387a1a471a371537143717031)) = box27686_20_gram1169_run0 := by decide +kernel

private theorem box27686_20_gram1169_run : box27686_20_gram1165_right.bind (run row27686Orientation.signs 26 0x84939840843084938073987197415041914087a3217363725471a341503140313270a940a073914387a1a471a371537143717031) = box27686_20_gram1169_run0 :=
  box27686_20_gram1169_run0_eq

private def box27686_20_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1169_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1169_left : Option (Grid 12) := box27686_20_gram1169_leftRows.map Grid.ofRows
private theorem box27686_20_gram1169_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1169_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1169_left := by decide +kernel

private def box27686_20_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1169_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1169_right : Option (Grid 12) := box27686_20_gram1169_rightRows.map Grid.ofRows
private theorem box27686_20_gram1169_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1169_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1169_right := by decide +kernel

private def box27686_20_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1169_left.bind (run row27686Orientation.signs 32 0xa965957496a3a6939783a653635263b996b8b39898a386213270a940984061a590a3a983827352738173a0738073a653635295718471547153717051a341a940984084a787a3527375a1a471a371))).map Grid.toRows)
private def box27686_20_gram1170_run0 : Option (Grid 12) := box27686_20_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1170_run0_eq : (box27686_20_gram1169_left.bind (run row27686Orientation.signs 32 0xa965957496a3a6939783a653635263b996b8b39898a386213270a940984061a590a3a983827352738173a0738073a653635295718471547153717051a341a940984084a787a3527375a1a471a371)) = box27686_20_gram1170_run0 := by decide +kernel

private def box27686_20_gram1170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1170_run0.bind (run row27686Orientation.signs 7 0xa965957496a3a6939783a6536352))).map Grid.toRows)
private def box27686_20_gram1170_run32 : Option (Grid 12) := box27686_20_gram1170_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1170_run32_eq : (box27686_20_gram1170_run0.bind (run row27686Orientation.signs 7 0xa965957496a3a6939783a6536352)) = box27686_20_gram1170_run32 := by decide +kernel

private theorem box27686_20_gram1170_run : box27686_20_gram1169_left.bind (run row27686Orientation.signs 39 0xa965957496a3a6939783a653635263b996b8b39898a386213270a940984061a590a3a983827352738173a0738073a653635295718471547153717051a341a940984084a787a3527375a1a471a371) = box27686_20_gram1170_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa965957496a3a6939783a653635263b996b8b39898a386213270a940984061a590a3a983827352738173a0738073a653635295718471547153717051a341a940984084a787a3527375a1a471a371 box27686_20_gram1170_run0_eq (box27686_20_gram1170_run32_eq)

def box27686_20_gram1170 : Tree 12 := .close 39 0xa965957496a3a6939783a653635263b996b8b39898a386213270a940984061a590a3a983827352738173a0738073a653635295718471547153717051a341a940984084a787a3527375a1a471a371
private theorem box27686_20_gram1170_checked : box27686_20_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1169_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1170_run (by decide +kernel)

private def box27686_20_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1169_right.bind (run row27686Orientation.signs 32 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740914096b861a590a382738173807384718741a6218621a940984061a590a382738173807384718741a62161a58173765363528471a05187415031a621a94061a597a387a392a390a38493a983a27352738173a073a653635284715371a051a341a940984084a787a390a380a3a9835273a0738073507387a175a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1171_run0 : Option (Grid 12) := box27686_20_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1171_run0_eq : (box27686_20_gram1169_right.bind (run row27686Orientation.signs 32 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740914096b861a590a382738173807384718741a6218621a940984061a590a382738173807384718741a62161a58173765363528471a05187415031a621a94061a597a387a392a390a38493a983a27352738173a073a653635284715371a051a341a940984084a787a390a380a3a9835273a0738073507387a175a1a471a051a341)) = box27686_20_gram1171_run0 := by decide +kernel

private def box27686_20_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1171_run0.bind (run row27686Orientation.signs 32 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740914096b861a590a382738173807384718741a6218621a940984061a590a382738173807384718741a62161a58173765363528471a05187415031a621a94061a5))).map Grid.toRows)
private def box27686_20_gram1171_run32 : Option (Grid 12) := box27686_20_gram1171_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1171_run32_eq : (box27686_20_gram1171_run0.bind (run row27686Orientation.signs 32 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740914096b861a590a382738173807384718741a6218621a940984061a590a382738173807384718741a62161a58173765363528471a05187415031a621a94061a5)) = box27686_20_gram1171_run32 := by decide +kernel

private def box27686_20_gram1171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1171_run32.bind (run row27686Orientation.signs 32 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740))).map Grid.toRows)
private def box27686_20_gram1171_run64 : Option (Grid 12) := box27686_20_gram1171_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1171_run64_eq : (box27686_20_gram1171_run32.bind (run row27686Orientation.signs 32 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740)) = box27686_20_gram1171_run64 := by decide +kernel

private def box27686_20_gram1171_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1171_run64.bind (run row27686Orientation.signs 11 0x409898b696a5a69395629671862186b996b861a58173))).map Grid.toRows)
private def box27686_20_gram1171_run96 : Option (Grid 12) := box27686_20_gram1171_run96Rows.map Grid.ofRows
private theorem box27686_20_gram1171_run96_eq : (box27686_20_gram1171_run64.bind (run row27686Orientation.signs 11 0x409898b696a5a69395629671862186b996b861a58173)) = box27686_20_gram1171_run96 := by decide +kernel

private theorem box27686_20_gram1171_run : box27686_20_gram1169_right.bind (run row27686Orientation.signs 107 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740914096b861a590a382738173807384718741a6218621a940984061a590a382738173807384718741a62161a58173765363528471a05187415031a621a94061a597a387a392a390a38493a983a27352738173a073a653635284715371a051a341a940984084a787a390a380a3a9835273a0738073507387a175a1a471a051a341) = box27686_20_gram1171_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740914096b861a590a382738173807384718741a6218621a940984061a590a382738173807384718741a62161a58173765363528471a05187415031a621a94061a597a387a392a390a38493a983a27352738173a073a653635284715371a051a341a940984084a787a390a380a3a9835273a0738073507387a175a1a471a051a341 box27686_20_gram1171_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740914096b861a590a382738173807384718741a6218621a940984061a590a382738173807384718741a62161a58173765363528471a05187415031a621a94061a5 box27686_20_gram1171_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740 box27686_20_gram1171_run64_eq (box27686_20_gram1171_run96_eq)))

def box27686_20_gram1171 : Tree 12 := .close 107 0x409898b696a5a69395629671862186b996b861a58173769296719571847182618741a6218621a94086b996b861a576929671a6218621984086b996b861a58273817380737692967184718741a621862192a098409740914096b861a590a382738173807384718741a6218621a940984061a590a382738173807384718741a62161a58173765363528471a05187415031a621a94061a597a387a392a390a38493a983a27352738173a073a653635284715371a051a341a940984084a787a390a380a3a9835273a0738073507387a175a1a471a051a341
private theorem box27686_20_gram1171_checked : box27686_20_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1169_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1171_run (by decide +kernel)

def box27686_20_gram1169 : Tree 12 := .split 26 0x84939840843084938073987197415041914087a3217363725471a341503140313270a940a073914387a1a471a371537143717031 1 10 (127490167093844) box27686_20_gram1170 box27686_20_gram1171
private theorem box27686_20_gram1169_checked : box27686_20_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1165_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1169_run box27686_20_gram1169_left_eq box27686_20_gram1169_right_eq box27686_20_gram1170_checked box27686_20_gram1171_checked

def box27686_20_gram1165 : Tree 12 := .split 0 0x0 1 7 (-81674856769581) box27686_20_gram1166 box27686_20_gram1169
private theorem box27686_20_gram1165_checked : box27686_20_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1164_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1165_run box27686_20_gram1165_left_eq box27686_20_gram1165_right_eq box27686_20_gram1166_checked box27686_20_gram1169_checked

private theorem box27686_20_gram1172_run : box27686_20_gram1164_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1164_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1164_right

private def box27686_20_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1164_right 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1172_left : Option (Grid 12) := box27686_20_gram1172_leftRows.map Grid.ofRows
private theorem box27686_20_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1164_right 0 0 1 7 (-81674856769581) false = box27686_20_gram1172_left := by decide +kernel

private def box27686_20_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1164_right 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1172_right : Option (Grid 12) := box27686_20_gram1172_rightRows.map Grid.ofRows
private theorem box27686_20_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1164_right 0 0 1 7 (-81674856769581) true = box27686_20_gram1172_right := by decide +kernel

private def box27686_20_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1172_left.bind (run row27686Orientation.signs 23 0x9073974090738471849381939783987398719740914097a387a3a34140313270a940a0739143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1173_run0 : Option (Grid 12) := box27686_20_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1173_run0_eq : (box27686_20_gram1172_left.bind (run row27686Orientation.signs 23 0x9073974090738471849381939783987398719740914097a387a3a34140313270a940a0739143a471a37143717031)) = box27686_20_gram1173_run0 := by decide +kernel

private theorem box27686_20_gram1173_run : box27686_20_gram1172_left.bind (run row27686Orientation.signs 23 0x9073974090738471849381939783987398719740914097a387a3a34140313270a940a0739143a471a37143717031) = box27686_20_gram1173_run0 :=
  box27686_20_gram1173_run0_eq

private def box27686_20_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1173_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1173_left : Option (Grid 12) := box27686_20_gram1173_leftRows.map Grid.ofRows
private theorem box27686_20_gram1173_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1173_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1173_left := by decide +kernel

private def box27686_20_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1173_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1173_right : Option (Grid 12) := box27686_20_gram1173_rightRows.map Grid.ofRows
private theorem box27686_20_gram1173_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1173_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1173_right := by decide +kernel

private def box27686_20_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1173_left.bind (run row27686Orientation.signs 9 0xa094a084a983a073807387a1a481a471a371))).map Grid.toRows)
private def box27686_20_gram1174_run0 : Option (Grid 12) := box27686_20_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1174_run0_eq : (box27686_20_gram1173_left.bind (run row27686Orientation.signs 9 0xa094a084a983a073807387a1a481a471a371)) = box27686_20_gram1174_run0 := by decide +kernel

private theorem box27686_20_gram1174_run : box27686_20_gram1173_left.bind (run row27686Orientation.signs 9 0xa094a084a983a073807387a1a481a471a371) = box27686_20_gram1174_run0 :=
  box27686_20_gram1174_run0_eq

def box27686_20_gram1174 : Tree 12 := .close 9 0xa094a084a983a073807387a1a481a471a371
private theorem box27686_20_gram1174_checked : box27686_20_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1173_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1174_run (by decide +kernel)

private def box27686_20_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1173_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a273ba81b781b398b19898a3b1938741a341a940b398b794917498a397a3a9835273a07375a1a471a341))).map Grid.toRows)
private def box27686_20_gram1175_run0 : Option (Grid 12) := box27686_20_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1175_run0_eq : (box27686_20_gram1173_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a273ba81b781b398b19898a3b1938741a341a940b398b794917498a397a3a9835273a07375a1a471a341)) = box27686_20_gram1175_run0 := by decide +kernel

private theorem box27686_20_gram1175_run : box27686_20_gram1173_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a273ba81b781b398b19898a3b1938741a341a940b398b794917498a397a3a9835273a07375a1a471a341) = box27686_20_gram1175_run0 :=
  box27686_20_gram1175_run0_eq

def box27686_20_gram1175 : Tree 12 := .close 24 0x52b6b2a3b573a273ba81b781b398b19898a3b1938741a341a940b398b794917498a397a3a9835273a07375a1a471a341
private theorem box27686_20_gram1175_checked : box27686_20_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1173_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1175_run (by decide +kernel)

def box27686_20_gram1173 : Tree 12 := .split 23 0x9073974090738471849381939783987398719740914097a387a3a34140313270a940a0739143a471a37143717031 1 10 (127490167093844) box27686_20_gram1174 box27686_20_gram1175
private theorem box27686_20_gram1173_checked : box27686_20_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1172_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1173_run box27686_20_gram1173_left_eq box27686_20_gram1173_right_eq box27686_20_gram1174_checked box27686_20_gram1175_checked

private def box27686_20_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1172_right.bind (run row27686Orientation.signs 16 0x9740914087a38493217363729871a34197314031327087a39143a37143717031))).map Grid.toRows)
private def box27686_20_gram1176_run0 : Option (Grid 12) := box27686_20_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1176_run0_eq : (box27686_20_gram1172_right.bind (run row27686Orientation.signs 16 0x9740914087a38493217363729871a34197314031327087a39143a37143717031)) = box27686_20_gram1176_run0 := by decide +kernel

private theorem box27686_20_gram1176_run : box27686_20_gram1172_right.bind (run row27686Orientation.signs 16 0x9740914087a38493217363729871a34197314031327087a39143a37143717031) = box27686_20_gram1176_run0 :=
  box27686_20_gram1176_run0_eq

private def box27686_20_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1176_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1176_left : Option (Grid 12) := box27686_20_gram1176_leftRows.map Grid.ofRows
private theorem box27686_20_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1176_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1176_left := by decide +kernel

private def box27686_20_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1176_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1176_right : Option (Grid 12) := box27686_20_gram1176_rightRows.map Grid.ofRows
private theorem box27686_20_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1176_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1176_right := by decide +kernel

private def box27686_20_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1176_left.bind (run row27686Orientation.signs 32 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173769287a1ba81b78196718741a341862192a0a4903270a9409740b398b19861a5917498a390a3b1938193978382739173a073a65376926352a051705187415041503192a0a940b398b794917498a387a392a390a384938193a98397839873a2735273a073847154715371a341a940984084a787a3a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1177_run0 : Option (Grid 12) := box27686_20_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1177_run0_eq : (box27686_20_gram1176_left.bind (run row27686Orientation.signs 32 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173769287a1ba81b78196718741a341862192a0a4903270a9409740b398b19861a5917498a390a3b1938193978382739173a073a65376926352a051705187415041503192a0a940b398b794917498a387a392a390a384938193a98397839873a2735273a073847154715371a341a940984084a787a3a073807387a175a1a471a371)) = box27686_20_gram1177_run0 := by decide +kernel

private def box27686_20_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1177_run0.bind (run row27686Orientation.signs 32 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173769287a1ba81b78196718741a341862192a0a4903270a9409740b398b19861a5917498a390a3b1938193978382739173a073a65376926352a051705187415041))).map Grid.toRows)
private def box27686_20_gram1177_run32 : Option (Grid 12) := box27686_20_gram1177_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1177_run32_eq : (box27686_20_gram1177_run0.bind (run row27686Orientation.signs 32 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173769287a1ba81b78196718741a341862192a0a4903270a9409740b398b19861a5917498a390a3b1938193978382739173a073a65376926352a051705187415041)) = box27686_20_gram1177_run32 := by decide +kernel

private def box27686_20_gram1177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1177_run32.bind (run row27686Orientation.signs 15 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173))).map Grid.toRows)
private def box27686_20_gram1177_run64 : Option (Grid 12) := box27686_20_gram1177_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1177_run64_eq : (box27686_20_gram1177_run32.bind (run row27686Orientation.signs 15 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173)) = box27686_20_gram1177_run64 := by decide +kernel

private theorem box27686_20_gram1177_run : box27686_20_gram1176_left.bind (run row27686Orientation.signs 79 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173769287a1ba81b78196718741a341862192a0a4903270a9409740b398b19861a5917498a390a3b1938193978382739173a073a65376926352a051705187415041503192a0a940b398b794917498a387a392a390a384938193a98397839873a2735273a073847154715371a341a940984084a787a3a073807387a175a1a471a371) = box27686_20_gram1177_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173769287a1ba81b78196718741a341862192a0a4903270a9409740b398b19861a5917498a390a3b1938193978382739173a073a65376926352a051705187415041503192a0a940b398b794917498a387a392a390a384938193a98397839873a2735273a073847154715371a341a940984084a787a3a073807387a175a1a471a371 box27686_20_gram1177_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173769287a1ba81b78196718741a341862192a0a4903270a9409740b398b19861a5917498a390a3b1938193978382739173a073a65376926352a051705187415041 box27686_20_gram1177_run32_eq (box27686_20_gram1177_run64_eq))

def box27686_20_gram1177 : Tree 12 := .close 79 0x956296719571973196b852b6917498a3b2a392a39783b573a27352739173769287a1ba81b78196718741a341862192a0a4903270a9409740b398b19861a5917498a390a3b1938193978382739173a073a65376926352a051705187415041503192a0a940b398b794917498a387a392a390a384938193a98397839873a2735273a073847154715371a341a940984084a787a3a073807387a175a1a471a371
private theorem box27686_20_gram1177_checked : box27686_20_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1177_run (by decide +kernel)

private def box27686_20_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1176_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b996b861a590a3827380737692967184718741a621862196b861a581938273769296718741a621862192a0a94098409740914061a590a382738073769284718741a62161a5a62192a061a597838173a6536352a05187415031a940984087a392a390a38493a983a2735273817384715371a341a940984084a787a3a0738073507387a175a1a471a341))).map Grid.toRows)
private def box27686_20_gram1178_run0 : Option (Grid 12) := box27686_20_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1178_run0_eq : (box27686_20_gram1176_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b996b861a590a3827380737692967184718741a621862196b861a581938273769296718741a621862192a0a94098409740914061a590a382738073769284718741a62161a5a62192a061a597838173a6536352a05187415031a940984087a392a390a38493a983a2735273817384715371a341a940984084a787a3a0738073507387a175a1a471a341)) = box27686_20_gram1178_run0 := by decide +kernel

private def box27686_20_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1178_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b996b861a590a3827380737692967184718741a621862196b861a581938273769296718741a621862192a0a94098409740914061a590a382738073769284718741a62161a5a62192a0))).map Grid.toRows)
private def box27686_20_gram1178_run32 : Option (Grid 12) := box27686_20_gram1178_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1178_run32_eq : (box27686_20_gram1178_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b996b861a590a3827380737692967184718741a621862196b861a581938273769296718741a621862192a0a94098409740914061a590a382738073769284718741a62161a5a62192a0)) = box27686_20_gram1178_run32 := by decide +kernel

private def box27686_20_gram1178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1178_run32.bind (run row27686Orientation.signs 14 0x63b996b8b39898b69671862176216321984086b996b861a590a38273))).map Grid.toRows)
private def box27686_20_gram1178_run64 : Option (Grid 12) := box27686_20_gram1178_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1178_run64_eq : (box27686_20_gram1178_run32.bind (run row27686Orientation.signs 14 0x63b996b8b39898b69671862176216321984086b996b861a590a38273)) = box27686_20_gram1178_run64 := by decide +kernel

private theorem box27686_20_gram1178_run : box27686_20_gram1176_right.bind (run row27686Orientation.signs 78 0x63b996b8b39898b69671862176216321984086b996b861a590a3827380737692967184718741a621862196b861a581938273769296718741a621862192a0a94098409740914061a590a382738073769284718741a62161a5a62192a061a597838173a6536352a05187415031a940984087a392a390a38493a983a2735273817384715371a341a940984084a787a3a0738073507387a175a1a471a341) = box27686_20_gram1178_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63b996b8b39898b69671862176216321984086b996b861a590a3827380737692967184718741a621862196b861a581938273769296718741a621862192a0a94098409740914061a590a382738073769284718741a62161a5a62192a061a597838173a6536352a05187415031a940984087a392a390a38493a983a2735273817384715371a341a940984084a787a3a0738073507387a175a1a471a341 box27686_20_gram1178_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b69671862176216321984086b996b861a590a3827380737692967184718741a621862196b861a581938273769296718741a621862192a0a94098409740914061a590a382738073769284718741a62161a5a62192a0 box27686_20_gram1178_run32_eq (box27686_20_gram1178_run64_eq))

def box27686_20_gram1178 : Tree 12 := .close 78 0x63b996b8b39898b69671862176216321984086b996b861a590a3827380737692967184718741a621862196b861a581938273769296718741a621862192a0a94098409740914061a590a382738073769284718741a62161a5a62192a061a597838173a6536352a05187415031a940984087a392a390a38493a983a2735273817384715371a341a940984084a787a3a0738073507387a175a1a471a341
private theorem box27686_20_gram1178_checked : box27686_20_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1176_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1178_run (by decide +kernel)

def box27686_20_gram1176 : Tree 12 := .split 16 0x9740914087a38493217363729871a34197314031327087a39143a37143717031 1 10 (127490167093844) box27686_20_gram1177 box27686_20_gram1178
private theorem box27686_20_gram1176_checked : box27686_20_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1172_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1176_run box27686_20_gram1176_left_eq box27686_20_gram1176_right_eq box27686_20_gram1177_checked box27686_20_gram1178_checked

def box27686_20_gram1172 : Tree 12 := .split 0 0x0 1 7 (-81674856769581) box27686_20_gram1173 box27686_20_gram1176
private theorem box27686_20_gram1172_checked : box27686_20_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1164_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1172_run box27686_20_gram1172_left_eq box27686_20_gram1172_right_eq box27686_20_gram1173_checked box27686_20_gram1176_checked

def box27686_20_gram1164 : Tree 12 := .split 2 0x75a1a941 3 7 (29467159600769) box27686_20_gram1165 box27686_20_gram1172
theorem box27686_20_gram1164_checked : box27686_20_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1163_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1164_run box27686_20_gram1164_left_eq box27686_20_gram1164_right_eq box27686_20_gram1165_checked box27686_20_gram1172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
