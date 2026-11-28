module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram504_left.bind (run row27686Orientation.signs 12 0x403184309230957480a354714371a931a03175a371a3a073))).map Grid.toRows)
private def box27686_18_gram505_run0 : Option (Grid 12) := box27686_18_gram505_run0Rows.map Grid.ofRows
private theorem box27686_18_gram505_run0_eq : (box27686_18_gram504_left.bind (run row27686Orientation.signs 12 0x403184309230957480a354714371a931a03175a371a3a073)) = box27686_18_gram505_run0 := by decide +kernel

private theorem box27686_18_gram505_run : box27686_18_gram504_left.bind (run row27686Orientation.signs 12 0x403184309230957480a354714371a931a03175a371a3a073) = box27686_18_gram505_run0 :=
  box27686_18_gram505_run0_eq

private def box27686_18_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram505_run0 0 0 1 10 (174154045149265) false).map Grid.toRows)
private def box27686_18_gram505_left : Option (Grid 12) := box27686_18_gram505_leftRows.map Grid.ofRows
private theorem box27686_18_gram505_left_eq : splitChild? row27686Orientation.signs box27686_18_gram505_run0 0 0 1 10 (174154045149265) false = box27686_18_gram505_left := by decide +kernel

private def box27686_18_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram505_run0 0 0 1 10 (174154045149265) true).map Grid.toRows)
private def box27686_18_gram505_right : Option (Grid 12) := box27686_18_gram505_rightRows.map Grid.ofRows
private theorem box27686_18_gram505_right_eq : splitChild? row27686Orientation.signs box27686_18_gram505_run0 0 0 1 10 (174154045149265) true = box27686_18_gram505_right := by decide +kernel

private def box27686_18_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram505_left.bind (run row27686Orientation.signs 14 0xa031984097a380a380738471a341a031a94087a387a175a1a471a341))).map Grid.toRows)
private def box27686_18_gram506_run0 : Option (Grid 12) := box27686_18_gram506_run0Rows.map Grid.ofRows
private theorem box27686_18_gram506_run0_eq : (box27686_18_gram505_left.bind (run row27686Orientation.signs 14 0xa031984097a380a380738471a341a031a94087a387a175a1a471a341)) = box27686_18_gram506_run0 := by decide +kernel

private theorem box27686_18_gram506_run : box27686_18_gram505_left.bind (run row27686Orientation.signs 14 0xa031984097a380a380738471a341a031a94087a387a175a1a471a341) = box27686_18_gram506_run0 :=
  box27686_18_gram506_run0_eq

private def box27686_18_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram506_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram506_left : Option (Grid 12) := box27686_18_gram506_leftRows.map Grid.ofRows
private theorem box27686_18_gram506_left_eq : splitChild? row27686Orientation.signs box27686_18_gram506_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram506_left := by decide +kernel

private def box27686_18_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram506_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram506_right : Option (Grid 12) := box27686_18_gram506_rightRows.map Grid.ofRows
private theorem box27686_18_gram506_right_eq : splitChild? row27686Orientation.signs box27686_18_gram506_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram506_right := by decide +kernel

private def box27686_18_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram506_left.bind (run row27686Orientation.signs 32 0xb795b7857583b573957385738753b732b7817581537185b995b8b7a8b398b198b26575a38793b193ba839873b573957385735273917385a1537132709740b3a8b398b79497a387a375a381a3a983b783987387a175a1a371537170314031974097a387a381a371a390a370a3a983a073a37143717031))).map Grid.toRows)
private def box27686_18_gram507_run0 : Option (Grid 12) := box27686_18_gram507_run0Rows.map Grid.ofRows
private theorem box27686_18_gram507_run0_eq : (box27686_18_gram506_left.bind (run row27686Orientation.signs 32 0xb795b7857583b573957385738753b732b7817581537185b995b8b7a8b398b198b26575a38793b193ba839873b573957385735273917385a1537132709740b3a8b398b79497a387a375a381a3a983b783987387a175a1a371537170314031974097a387a381a371a390a370a3a983a073a37143717031)) = box27686_18_gram507_run0 := by decide +kernel

private def box27686_18_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram507_run0.bind (run row27686Orientation.signs 27 0xb795b7857583b573957385738753b732b7817581537185b995b8b7a8b398b198b26575a38793b193ba839873b5739573857352739173))).map Grid.toRows)
private def box27686_18_gram507_run32 : Option (Grid 12) := box27686_18_gram507_run32Rows.map Grid.ofRows
private theorem box27686_18_gram507_run32_eq : (box27686_18_gram507_run0.bind (run row27686Orientation.signs 27 0xb795b7857583b573957385738753b732b7817581537185b995b8b7a8b398b198b26575a38793b193ba839873b5739573857352739173)) = box27686_18_gram507_run32 := by decide +kernel

private theorem box27686_18_gram507_run : box27686_18_gram506_left.bind (run row27686Orientation.signs 59 0xb795b7857583b573957385738753b732b7817581537185b995b8b7a8b398b198b26575a38793b193ba839873b573957385735273917385a1537132709740b3a8b398b79497a387a375a381a3a983b783987387a175a1a371537170314031974097a387a381a371a390a370a3a983a073a37143717031) = box27686_18_gram507_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb795b7857583b573957385738753b732b7817581537185b995b8b7a8b398b198b26575a38793b193ba839873b573957385735273917385a1537132709740b3a8b398b79497a387a375a381a3a983b783987387a175a1a371537170314031974097a387a381a371a390a370a3a983a073a37143717031 box27686_18_gram507_run0_eq (box27686_18_gram507_run32_eq)

def box27686_18_gram507 : Tree 12 := .close 59 0xb795b7857583b573957385738753b732b7817581537185b995b8b7a8b398b198b26575a38793b193ba839873b573957385735273917385a1537132709740b3a8b398b79497a387a375a381a3a983b783987387a175a1a371537170314031974097a387a381a371a390a370a3a983a073a37143717031
private theorem box27686_18_gram507_checked : box27686_18_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram506_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram507_run (by decide +kernel)

private def box27686_18_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram506_right.bind (run row27686Orientation.signs 4 0xa2733270a0737031))).map Grid.toRows)
private def box27686_18_gram508_run0 : Option (Grid 12) := box27686_18_gram508_run0Rows.map Grid.ofRows
private theorem box27686_18_gram508_run0_eq : (box27686_18_gram506_right.bind (run row27686Orientation.signs 4 0xa2733270a0737031)) = box27686_18_gram508_run0 := by decide +kernel

private theorem box27686_18_gram508_run : box27686_18_gram506_right.bind (run row27686Orientation.signs 4 0xa2733270a0737031) = box27686_18_gram508_run0 :=
  box27686_18_gram508_run0_eq

private def box27686_18_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram508_run0 0 0 1 7 (-104618004867966) false).map Grid.toRows)
private def box27686_18_gram508_left : Option (Grid 12) := box27686_18_gram508_leftRows.map Grid.ofRows
private theorem box27686_18_gram508_left_eq : splitChild? row27686Orientation.signs box27686_18_gram508_run0 0 0 1 7 (-104618004867966) false = box27686_18_gram508_left := by decide +kernel

private def box27686_18_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram508_run0 0 0 1 7 (-104618004867966) true).map Grid.toRows)
private def box27686_18_gram508_right : Option (Grid 12) := box27686_18_gram508_rightRows.map Grid.ofRows
private theorem box27686_18_gram508_right_eq : splitChild? row27686Orientation.signs box27686_18_gram508_run0 0 0 1 7 (-104618004867966) true = box27686_18_gram508_right := by decide +kernel

private def box27686_18_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram508_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573ba81b781b7a8b398b198b3758793b193ba83b783987353719740b398b79475a390a3879397839873a2735273917340313270a940974087a375a1a371537143717031))).map Grid.toRows)
private def box27686_18_gram509_run0 : Option (Grid 12) := box27686_18_gram509_run0Rows.map Grid.ofRows
private theorem box27686_18_gram509_run0_eq : (box27686_18_gram508_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573ba81b781b7a8b398b198b3758793b193ba83b783987353719740b398b79475a390a3879397839873a2735273917340313270a940974087a375a1a371537143717031)) = box27686_18_gram509_run0 := by decide +kernel

private def box27686_18_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram509_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573ba81))).map Grid.toRows)
private def box27686_18_gram509_run32 : Option (Grid 12) := box27686_18_gram509_run32Rows.map Grid.ofRows
private theorem box27686_18_gram509_run32_eq : (box27686_18_gram509_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573ba81)) = box27686_18_gram509_run32 := by decide +kernel

private theorem box27686_18_gram509_run : box27686_18_gram508_left.bind (run row27686Orientation.signs 37 0x52b6b265b2a3b573ba81b781b7a8b398b198b3758793b193ba83b783987353719740b398b79475a390a3879397839873a2735273917340313270a940974087a375a1a371537143717031) = box27686_18_gram509_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b2a3b573ba81b781b7a8b398b198b3758793b193ba83b783987353719740b398b79475a390a3879397839873a2735273917340313270a940974087a375a1a371537143717031 box27686_18_gram509_run0_eq (box27686_18_gram509_run32_eq)

def box27686_18_gram509 : Tree 12 := .close 37 0x52b6b265b2a3b573ba81b781b7a8b398b198b3758793b193ba83b783987353719740b398b79475a390a3879397839873a2735273917340313270a940974087a375a1a371537143717031
private theorem box27686_18_gram509_checked : box27686_18_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram509_run (by decide +kernel)

private def box27686_18_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram508_right.bind (run row27686Orientation.signs 32 0x9174915491a35493a95397539562965296a092a095b692a390a3b5739573a273527360525471537196a032a0a9409740b398a675b79497a375a390a3b7839873a2735273605287a1a4715371a0315031403132a0a940974087a375a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0))).map Grid.toRows)
private def box27686_18_gram510_run0 : Option (Grid 12) := box27686_18_gram510_run0Rows.map Grid.ofRows
private theorem box27686_18_gram510_run0_eq : (box27686_18_gram508_right.bind (run row27686Orientation.signs 32 0x9174915491a35493a95397539562965296a092a095b692a390a3b5739573a273527360525471537196a032a0a9409740b398a675b79497a375a390a3b7839873a2735273605287a1a4715371a0315031403132a0a940974087a375a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0)) = box27686_18_gram510_run0 := by decide +kernel

private def box27686_18_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram510_run0.bind (run row27686Orientation.signs 28 0x9174915491a35493a95397539562965296a092a095b692a390a3b5739573a273527360525471537196a032a0a9409740b398a675b79497a3))).map Grid.toRows)
private def box27686_18_gram510_run32 : Option (Grid 12) := box27686_18_gram510_run32Rows.map Grid.ofRows
private theorem box27686_18_gram510_run32_eq : (box27686_18_gram510_run0.bind (run row27686Orientation.signs 28 0x9174915491a35493a95397539562965296a092a095b692a390a3b5739573a273527360525471537196a032a0a9409740b398a675b79497a3)) = box27686_18_gram510_run32 := by decide +kernel

private theorem box27686_18_gram510_run : box27686_18_gram508_right.bind (run row27686Orientation.signs 60 0x9174915491a35493a95397539562965296a092a095b692a390a3b5739573a273527360525471537196a032a0a9409740b398a675b79497a375a390a3b7839873a2735273605287a1a4715371a0315031403132a0a940974087a375a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0) = box27686_18_gram510_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x9174915491a35493a95397539562965296a092a095b692a390a3b5739573a273527360525471537196a032a0a9409740b398a675b79497a375a390a3b7839873a2735273605287a1a4715371a0315031403132a0a940974087a375a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0 box27686_18_gram510_run0_eq (box27686_18_gram510_run32_eq)

def box27686_18_gram510 : Tree 12 := .close 60 0x9174915491a35493a95397539562965296a092a095b692a390a3b5739573a273527360525471537196a032a0a9409740b398a675b79497a375a390a3b7839873a2735273605287a1a4715371a0315031403132a0a940974087a375a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0
private theorem box27686_18_gram510_checked : box27686_18_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram508_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram510_run (by decide +kernel)

def box27686_18_gram508 : Tree 12 := .split 4 0xa2733270a0737031 1 7 (-104618004867966) box27686_18_gram509 box27686_18_gram510
private theorem box27686_18_gram508_checked : box27686_18_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram506_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram508_run box27686_18_gram508_left_eq box27686_18_gram508_right_eq box27686_18_gram509_checked box27686_18_gram510_checked

def box27686_18_gram506 : Tree 12 := .split 14 0xa031984097a380a380738471a341a031a94087a387a175a1a471a341 3 7 (-18970789882913) box27686_18_gram507 box27686_18_gram508
private theorem box27686_18_gram506_checked : box27686_18_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram505_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram506_run box27686_18_gram506_left_eq box27686_18_gram506_right_eq box27686_18_gram507_checked box27686_18_gram508_checked

private def box27686_18_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram505_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram511_run0 : Option (Grid 12) := box27686_18_gram511_run0Rows.map Grid.ofRows
private theorem box27686_18_gram511_run0_eq : (box27686_18_gram505_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram511_run0 := by decide +kernel

private theorem box27686_18_gram511_run : box27686_18_gram505_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram511_run0 :=
  box27686_18_gram511_run0_eq

def box27686_18_gram511 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram511_checked : box27686_18_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram511_run (by decide +kernel)

def box27686_18_gram505 : Tree 12 := .split 12 0x403184309230957480a354714371a931a03175a371a3a073 1 10 (174154045149265) box27686_18_gram506 box27686_18_gram511
theorem box27686_18_gram505_checked : box27686_18_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram504_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram505_run box27686_18_gram505_left_eq box27686_18_gram505_right_eq box27686_18_gram506_checked box27686_18_gram511_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
