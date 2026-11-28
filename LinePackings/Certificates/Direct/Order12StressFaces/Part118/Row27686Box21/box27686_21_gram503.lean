module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram502_left.bind (run row27686Orientation.signs 3 0x507343717031))).map Grid.toRows)
private def box27686_21_gram503_run0 : Option (Grid 12) := box27686_21_gram503_run0Rows.map Grid.ofRows
private theorem box27686_21_gram503_run0_eq : (box27686_21_gram502_left.bind (run row27686Orientation.signs 3 0x507343717031)) = box27686_21_gram503_run0 := by decide +kernel

private theorem box27686_21_gram503_run : box27686_21_gram502_left.bind (run row27686Orientation.signs 3 0x507343717031) = box27686_21_gram503_run0 :=
  box27686_21_gram503_run0_eq

private def box27686_21_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram503_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram503_left : Option (Grid 12) := box27686_21_gram503_leftRows.map Grid.ofRows
private theorem box27686_21_gram503_left_eq : splitChild? row27686Orientation.signs box27686_21_gram503_run0 0 0 1 10 (150695091889019) false = box27686_21_gram503_left := by decide +kernel

private def box27686_21_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram503_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram503_right : Option (Grid 12) := box27686_21_gram503_rightRows.map Grid.ofRows
private theorem box27686_21_gram503_right_eq : splitChild? row27686Orientation.signs box27686_21_gram503_run0 0 0 1 10 (150695091889019) true = box27686_21_gram503_right := by decide +kernel

private def box27686_21_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram503_left.bind (run row27686Orientation.signs 4 0x87a387a175a1a341))).map Grid.toRows)
private def box27686_21_gram504_run0 : Option (Grid 12) := box27686_21_gram504_run0Rows.map Grid.ofRows
private theorem box27686_21_gram504_run0_eq : (box27686_21_gram503_left.bind (run row27686Orientation.signs 4 0x87a387a175a1a341)) = box27686_21_gram504_run0 := by decide +kernel

private theorem box27686_21_gram504_run : box27686_21_gram503_left.bind (run row27686Orientation.signs 4 0x87a387a175a1a341) = box27686_21_gram504_run0 :=
  box27686_21_gram504_run0_eq

private def box27686_21_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram504_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram504_left : Option (Grid 12) := box27686_21_gram504_leftRows.map Grid.ofRows
private theorem box27686_21_gram504_left_eq : splitChild? row27686Orientation.signs box27686_21_gram504_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram504_left := by decide +kernel

private def box27686_21_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram504_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram504_right : Option (Grid 12) := box27686_21_gram504_rightRows.map Grid.ofRows
private theorem box27686_21_gram504_right_eq : splitChild? row27686Orientation.signs box27686_21_gram504_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram504_right := by decide +kernel

private def box27686_21_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram504_left.bind (run row27686Orientation.signs 16 0xa940984084938471a0514031981084a787a38073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_21_gram505_run0 : Option (Grid 12) := box27686_21_gram505_run0Rows.map Grid.ofRows
private theorem box27686_21_gram505_run0_eq : (box27686_21_gram504_left.bind (run row27686Orientation.signs 16 0xa940984084938471a0514031981084a787a38073914375a1a471a37143717031)) = box27686_21_gram505_run0 := by decide +kernel

private theorem box27686_21_gram505_run : box27686_21_gram504_left.bind (run row27686Orientation.signs 16 0xa940984084938471a0514031981084a787a38073914375a1a471a37143717031) = box27686_21_gram505_run0 :=
  box27686_21_gram505_run0_eq

private def box27686_21_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram505_run0 0 0 3 7 (206297789457) false).map Grid.toRows)
private def box27686_21_gram505_left : Option (Grid 12) := box27686_21_gram505_leftRows.map Grid.ofRows
private theorem box27686_21_gram505_left_eq : splitChild? row27686Orientation.signs box27686_21_gram505_run0 0 0 3 7 (206297789457) false = box27686_21_gram505_left := by decide +kernel

private def box27686_21_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram505_run0 0 0 3 7 (206297789457) true).map Grid.toRows)
private def box27686_21_gram505_right : Option (Grid 12) := box27686_21_gram505_rightRows.map Grid.ofRows
private theorem box27686_21_gram505_right_eq : splitChild? row27686Orientation.signs box27686_21_gram505_run0 0 0 3 7 (206297789457) true = box27686_21_gram505_right := by decide +kernel

private def box27686_21_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram505_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b1988793b1939173817390739740b398879398735273a0739073974097a387a3a37170313270))).map Grid.toRows)
private def box27686_21_gram506_run0 : Option (Grid 12) := box27686_21_gram506_run0Rows.map Grid.ofRows
private theorem box27686_21_gram506_run0_eq : (box27686_21_gram505_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b1988793b1939173817390739740b398879398735273a0739073974097a387a3a37170313270)) = box27686_21_gram506_run0 := by decide +kernel

private theorem box27686_21_gram506_run : box27686_21_gram505_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b1988793b1939173817390739740b398879398735273a0739073974097a387a3a37170313270) = box27686_21_gram506_run0 :=
  box27686_21_gram506_run0_eq

def box27686_21_gram506 : Tree 12 := .close 29 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b1988793b1939173817390739740b398879398735273a0739073974097a387a3a37170313270
private theorem box27686_21_gram506_checked : box27686_21_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram505_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram506_run (by decide +kernel)

private def box27686_21_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram505_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573ba81b781b3a9b1988793b193987391738173a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a983a371537143717031))).map Grid.toRows)
private def box27686_21_gram507_run0 : Option (Grid 12) := box27686_21_gram507_run0Rows.map Grid.ofRows
private theorem box27686_21_gram507_run0_eq : (box27686_21_gram505_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573ba81b781b3a9b1988793b193987391738173a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a983a371537143717031)) = box27686_21_gram507_run0 := by decide +kernel

private def box27686_21_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram507_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573ba81))).map Grid.toRows)
private def box27686_21_gram507_run32 : Option (Grid 12) := box27686_21_gram507_run32Rows.map Grid.ofRows
private theorem box27686_21_gram507_run32_eq : (box27686_21_gram507_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573ba81)) = box27686_21_gram507_run32 := by decide +kernel

private theorem box27686_21_gram507_run : box27686_21_gram505_right.bind (run row27686Orientation.signs 37 0x52b6b265b2a3b573ba81b781b3a9b1988793b193987391738173a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a983a371537143717031) = box27686_21_gram507_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b2a3b573ba81b781b3a9b1988793b193987391738173a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a983a371537143717031 box27686_21_gram507_run0_eq (box27686_21_gram507_run32_eq)

def box27686_21_gram507 : Tree 12 := .close 37 0x52b6b265b2a3b573ba81b781b3a9b1988793b193987391738173a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a983a371537143717031
private theorem box27686_21_gram507_checked : box27686_21_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram507_run (by decide +kernel)

def box27686_21_gram505 : Tree 12 := .split 16 0xa940984084938471a0514031981084a787a38073914375a1a471a37143717031 3 7 (206297789457) box27686_21_gram506 box27686_21_gram507
private theorem box27686_21_gram505_checked : box27686_21_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram504_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram505_run box27686_21_gram505_left_eq box27686_21_gram505_right_eq box27686_21_gram506_checked box27686_21_gram507_checked

private def box27686_21_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram504_right.bind (run row27686Orientation.signs 22 0x9840849380738471984087a384939731403184a7807398539543914387a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram508_run0 : Option (Grid 12) := box27686_21_gram508_run0Rows.map Grid.ofRows
private theorem box27686_21_gram508_run0_eq : (box27686_21_gram504_right.bind (run row27686Orientation.signs 22 0x9840849380738471984087a384939731403184a7807398539543914387a175a154a1a471a371537143717031)) = box27686_21_gram508_run0 := by decide +kernel

private theorem box27686_21_gram508_run : box27686_21_gram504_right.bind (run row27686Orientation.signs 22 0x9840849380738471984087a384939731403184a7807398539543914387a175a154a1a471a371537143717031) = box27686_21_gram508_run0 :=
  box27686_21_gram508_run0_eq

private def box27686_21_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram508_run0 0 0 3 7 (206297789457) false).map Grid.toRows)
private def box27686_21_gram508_left : Option (Grid 12) := box27686_21_gram508_leftRows.map Grid.ofRows
private theorem box27686_21_gram508_left_eq : splitChild? row27686Orientation.signs box27686_21_gram508_run0 0 0 3 7 (206297789457) false = box27686_21_gram508_left := by decide +kernel

private def box27686_21_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram508_run0 0 0 3 7 (206297789457) true).map Grid.toRows)
private def box27686_21_gram508_right : Option (Grid 12) := box27686_21_gram508_rightRows.map Grid.ofRows
private theorem box27686_21_gram508_right_eq : splitChild? row27686Orientation.signs box27686_21_gram508_run0 0 0 3 7 (206297789457) true = box27686_21_gram508_right := by decide +kernel

private def box27686_21_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram508_left.bind (run row27686Orientation.signs 32 0x5296967395737692956276919681637186216321974086b996b861a592a39671a6218621a94086b996b861a58173907376a29671a621862192a061a58793a62161a5978398738273527391738173a653765363525371a051a94097409140632087a375a38793a27352732173a0739073507363726052a34150314031327097405273a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram509_run0 : Option (Grid 12) := box27686_21_gram509_run0Rows.map Grid.ofRows
private theorem box27686_21_gram509_run0_eq : (box27686_21_gram508_left.bind (run row27686Orientation.signs 32 0x5296967395737692956276919681637186216321974086b996b861a592a39671a6218621a94086b996b861a58173907376a29671a621862192a061a58793a62161a5978398738273527391738173a653765363525371a051a94097409140632087a375a38793a27352732173a0739073507363726052a34150314031327097405273a3715371437170313270)) = box27686_21_gram509_run0 := by decide +kernel

private def box27686_21_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram509_run0.bind (run row27686Orientation.signs 32 0x5296967395737692956276919681637186216321974086b996b861a592a39671a6218621a94086b996b861a58173907376a29671a621862192a061a58793a62161a597839873827352739173))).map Grid.toRows)
private def box27686_21_gram509_run32 : Option (Grid 12) := box27686_21_gram509_run32Rows.map Grid.ofRows
private theorem box27686_21_gram509_run32_eq : (box27686_21_gram509_run0.bind (run row27686Orientation.signs 32 0x5296967395737692956276919681637186216321974086b996b861a592a39671a6218621a94086b996b861a58173907376a29671a621862192a061a58793a62161a597839873827352739173)) = box27686_21_gram509_run32 := by decide +kernel

private def box27686_21_gram509_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram509_run32.bind (run row27686Orientation.signs 6 0x529696739573769295627691))).map Grid.toRows)
private def box27686_21_gram509_run64 : Option (Grid 12) := box27686_21_gram509_run64Rows.map Grid.ofRows
private theorem box27686_21_gram509_run64_eq : (box27686_21_gram509_run32.bind (run row27686Orientation.signs 6 0x529696739573769295627691)) = box27686_21_gram509_run64 := by decide +kernel

private theorem box27686_21_gram509_run : box27686_21_gram508_left.bind (run row27686Orientation.signs 70 0x5296967395737692956276919681637186216321974086b996b861a592a39671a6218621a94086b996b861a58173907376a29671a621862192a061a58793a62161a5978398738273527391738173a653765363525371a051a94097409140632087a375a38793a27352732173a0739073507363726052a34150314031327097405273a3715371437170313270) = box27686_21_gram509_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x5296967395737692956276919681637186216321974086b996b861a592a39671a6218621a94086b996b861a58173907376a29671a621862192a061a58793a62161a5978398738273527391738173a653765363525371a051a94097409140632087a375a38793a27352732173a0739073507363726052a34150314031327097405273a3715371437170313270 box27686_21_gram509_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x5296967395737692956276919681637186216321974086b996b861a592a39671a6218621a94086b996b861a58173907376a29671a621862192a061a58793a62161a597839873827352739173 box27686_21_gram509_run32_eq (box27686_21_gram509_run64_eq))

def box27686_21_gram509 : Tree 12 := .close 70 0x5296967395737692956276919681637186216321974086b996b861a592a39671a6218621a94086b996b861a58173907376a29671a621862192a061a58793a62161a5978398738273527391738173a653765363525371a051a94097409140632087a375a38793a27352732173a0739073507363726052a34150314031327097405273a3715371437170313270
private theorem box27686_21_gram509_checked : box27686_21_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram509_run (by decide +kernel)

private def box27686_21_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram508_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696737692769196818621632186b996b861a59671a621862161a58273817376a2a62161a5879398739173a653635292a097409140632087a392a390a3a983a27352732173a0736052a341503140313270a9405273a073a37163715371437170313270))).map Grid.toRows)
private def box27686_21_gram510_run0 : Option (Grid 12) := box27686_21_gram510_run0Rows.map Grid.ofRows
private theorem box27686_21_gram510_run0_eq : (box27686_21_gram508_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696737692769196818621632186b996b861a59671a621862161a58273817376a2a62161a5879398739173a653635292a097409140632087a392a390a3a983a27352732173a0736052a341503140313270a9405273a073a37163715371437170313270)) = box27686_21_gram510_run0 := by decide +kernel

private def box27686_21_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram510_run0.bind (run row27686Orientation.signs 20 0x63b8b39898b696737692769196818621632186b996b861a59671a621862161a58273817376a2a621))).map Grid.toRows)
private def box27686_21_gram510_run32 : Option (Grid 12) := box27686_21_gram510_run32Rows.map Grid.ofRows
private theorem box27686_21_gram510_run32_eq : (box27686_21_gram510_run0.bind (run row27686Orientation.signs 20 0x63b8b39898b696737692769196818621632186b996b861a59671a621862161a58273817376a2a621)) = box27686_21_gram510_run32 := by decide +kernel

private theorem box27686_21_gram510_run : box27686_21_gram508_right.bind (run row27686Orientation.signs 52 0x63b8b39898b696737692769196818621632186b996b861a59671a621862161a58273817376a2a62161a5879398739173a653635292a097409140632087a392a390a3a983a27352732173a0736052a341503140313270a9405273a073a37163715371437170313270) = box27686_21_gram510_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b8b39898b696737692769196818621632186b996b861a59671a621862161a58273817376a2a62161a5879398739173a653635292a097409140632087a392a390a3a983a27352732173a0736052a341503140313270a9405273a073a37163715371437170313270 box27686_21_gram510_run0_eq (box27686_21_gram510_run32_eq)

def box27686_21_gram510 : Tree 12 := .close 52 0x63b8b39898b696737692769196818621632186b996b861a59671a621862161a58273817376a2a62161a5879398739173a653635292a097409140632087a392a390a3a983a27352732173a0736052a341503140313270a9405273a073a37163715371437170313270
private theorem box27686_21_gram510_checked : box27686_21_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram508_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram510_run (by decide +kernel)

def box27686_21_gram508 : Tree 12 := .split 22 0x9840849380738471984087a384939731403184a7807398539543914387a175a154a1a471a371537143717031 3 7 (206297789457) box27686_21_gram509 box27686_21_gram510
private theorem box27686_21_gram508_checked : box27686_21_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram504_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram508_run box27686_21_gram508_left_eq box27686_21_gram508_right_eq box27686_21_gram509_checked box27686_21_gram510_checked

def box27686_21_gram504 : Tree 12 := .split 4 0x87a387a175a1a341 1 7 (-104969822908417) box27686_21_gram505 box27686_21_gram508
private theorem box27686_21_gram504_checked : box27686_21_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram503_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram504_run box27686_21_gram504_left_eq box27686_21_gram504_right_eq box27686_21_gram505_checked box27686_21_gram508_checked

private def box27686_21_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram503_right.bind (run row27686Orientation.signs 16 0x9840849398a397a387a380a38471a341a031a94084a787a387a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram511_run0 : Option (Grid 12) := box27686_21_gram511_run0Rows.map Grid.ofRows
private theorem box27686_21_gram511_run0_eq : (box27686_21_gram503_right.bind (run row27686Orientation.signs 16 0x9840849398a397a387a380a38471a341a031a94084a787a387a1a471a051a341)) = box27686_21_gram511_run0 := by decide +kernel

private theorem box27686_21_gram511_run : box27686_21_gram503_right.bind (run row27686Orientation.signs 16 0x9840849398a397a387a380a38471a341a031a94084a787a387a1a471a051a341) = box27686_21_gram511_run0 :=
  box27686_21_gram511_run0_eq

private def box27686_21_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram511_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram511_left : Option (Grid 12) := box27686_21_gram511_leftRows.map Grid.ofRows
private theorem box27686_21_gram511_left_eq : splitChild? row27686Orientation.signs box27686_21_gram511_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram511_left := by decide +kernel

private def box27686_21_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram511_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram511_right : Option (Grid 12) := box27686_21_gram511_rightRows.map Grid.ofRows
private theorem box27686_21_gram511_right_eq : splitChild? row27686Orientation.signs box27686_21_gram511_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram511_right := by decide +kernel

private def box27686_21_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram511_left.bind (run row27686Orientation.signs 10 0x9740a34140319840807375a1a471847143717031))).map Grid.toRows)
private def box27686_21_gram512_run0 : Option (Grid 12) := box27686_21_gram512_run0Rows.map Grid.ofRows
private theorem box27686_21_gram512_run0_eq : (box27686_21_gram511_left.bind (run row27686Orientation.signs 10 0x9740a34140319840807375a1a471847143717031)) = box27686_21_gram512_run0 := by decide +kernel

private theorem box27686_21_gram512_run : box27686_21_gram511_left.bind (run row27686Orientation.signs 10 0x9740a34140319840807375a1a471847143717031) = box27686_21_gram512_run0 :=
  box27686_21_gram512_run0_eq

private def box27686_21_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram512_run0 0 0 3 7 (206297789457) false).map Grid.toRows)
private def box27686_21_gram512_left : Option (Grid 12) := box27686_21_gram512_leftRows.map Grid.ofRows
private theorem box27686_21_gram512_left_eq : splitChild? row27686Orientation.signs box27686_21_gram512_run0 0 0 3 7 (206297789457) false = box27686_21_gram512_left := by decide +kernel

private def box27686_21_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram512_run0 0 0 3 7 (206297789457) true).map Grid.toRows)
private def box27686_21_gram512_right : Option (Grid 12) := box27686_21_gram512_rightRows.map Grid.ofRows
private theorem box27686_21_gram512_right_eq : splitChild? row27686Orientation.signs box27686_21_gram512_run0 0 0 3 7 (206297789457) true = box27686_21_gram512_right := by decide +kernel

private def box27686_21_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram512_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57352739740b398b79487a38793b78397839873a273217390735371a34140313270974087a375a387939873537143717031))).map Grid.toRows)
private def box27686_21_gram513_run0 : Option (Grid 12) := box27686_21_gram513_run0Rows.map Grid.ofRows
private theorem box27686_21_gram513_run0_eq : (box27686_21_gram512_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57352739740b398b79487a38793b78397839873a273217390735371a34140313270974087a375a387939873537143717031)) = box27686_21_gram513_run0 := by decide +kernel

private def box27686_21_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram513_run0.bind (run row27686Orientation.signs 6 0xa15252b6b2a3b573ba32b732))).map Grid.toRows)
private def box27686_21_gram513_run32 : Option (Grid 12) := box27686_21_gram513_run32Rows.map Grid.ofRows
private theorem box27686_21_gram513_run32_eq : (box27686_21_gram513_run0.bind (run row27686Orientation.signs 6 0xa15252b6b2a3b573ba32b732)) = box27686_21_gram513_run32 := by decide +kernel

private theorem box27686_21_gram513_run : box27686_21_gram512_left.bind (run row27686Orientation.signs 38 0xa15252b6b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57352739740b398b79487a38793b78397839873a273217390735371a34140313270974087a375a387939873537143717031) = box27686_21_gram513_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa15252b6b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57352739740b398b79487a38793b78397839873a273217390735371a34140313270974087a375a387939873537143717031 box27686_21_gram513_run0_eq (box27686_21_gram513_run32_eq)

def box27686_21_gram513 : Tree 12 := .close 38 0xa15252b6b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57352739740b398b79487a38793b78397839873a273217390735371a34140313270974087a375a387939873537143717031
private theorem box27686_21_gram513_checked : box27686_21_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram513_run (by decide +kernel)

private def box27686_21_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram512_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b398b794b78397839873a27321739073a341403132709740b39887a375a3879397839873537143717031))).map Grid.toRows)
private def box27686_21_gram514_run0 : Option (Grid 12) := box27686_21_gram514_run0Rows.map Grid.ofRows
private theorem box27686_21_gram514_run0_eq : (box27686_21_gram512_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b398b794b78397839873a27321739073a341403132709740b39887a375a3879397839873537143717031)) = box27686_21_gram514_run0 := by decide +kernel

private def box27686_21_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram514_run0.bind (run row27686Orientation.signs 9 0xa15252b6b2a3b573b732ba81b781b7a8b398))).map Grid.toRows)
private def box27686_21_gram514_run32 : Option (Grid 12) := box27686_21_gram514_run32Rows.map Grid.ofRows
private theorem box27686_21_gram514_run32_eq : (box27686_21_gram514_run0.bind (run row27686Orientation.signs 9 0xa15252b6b2a3b573b732ba81b781b7a8b398)) = box27686_21_gram514_run32 := by decide +kernel

private theorem box27686_21_gram514_run : box27686_21_gram512_right.bind (run row27686Orientation.signs 41 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b398b794b78397839873a27321739073a341403132709740b39887a375a3879397839873537143717031) = box27686_21_gram514_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b398b794b78397839873a27321739073a341403132709740b39887a375a3879397839873537143717031 box27686_21_gram514_run0_eq (box27686_21_gram514_run32_eq)

def box27686_21_gram514 : Tree 12 := .close 41 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b398b794b78397839873a27321739073a341403132709740b39887a375a3879397839873537143717031
private theorem box27686_21_gram514_checked : box27686_21_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram514_run (by decide +kernel)

def box27686_21_gram512 : Tree 12 := .split 10 0x9740a34140319840807375a1a471847143717031 3 7 (206297789457) box27686_21_gram513 box27686_21_gram514
private theorem box27686_21_gram512_checked : box27686_21_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram511_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram512_run box27686_21_gram512_left_eq box27686_21_gram512_right_eq box27686_21_gram513_checked box27686_21_gram514_checked

private def box27686_21_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram511_right.bind (run row27686Orientation.signs 32 0xa9409740632090a3527360525031a94075a390a352735371a0515031a94075a35371a34140313270984097a387a38493a0738073507375a1a4718471a371637143717031))).map Grid.toRows)
private def box27686_21_gram515_run0 : Option (Grid 12) := box27686_21_gram515_run0Rows.map Grid.ofRows
private theorem box27686_21_gram515_run0_eq : (box27686_21_gram511_right.bind (run row27686Orientation.signs 32 0xa9409740632090a3527360525031a94075a390a352735371a0515031a94075a35371a34140313270984097a387a38493a0738073507375a1a4718471a371637143717031)) = box27686_21_gram515_run0 := by decide +kernel

private def box27686_21_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram515_run0.bind (run row27686Orientation.signs 2 0xa9409740))).map Grid.toRows)
private def box27686_21_gram515_run32 : Option (Grid 12) := box27686_21_gram515_run32Rows.map Grid.ofRows
private theorem box27686_21_gram515_run32_eq : (box27686_21_gram515_run0.bind (run row27686Orientation.signs 2 0xa9409740)) = box27686_21_gram515_run32 := by decide +kernel

private theorem box27686_21_gram515_run : box27686_21_gram511_right.bind (run row27686Orientation.signs 34 0xa9409740632090a3527360525031a94075a390a352735371a0515031a94075a35371a34140313270984097a387a38493a0738073507375a1a4718471a371637143717031) = box27686_21_gram515_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa9409740632090a3527360525031a94075a390a352735371a0515031a94075a35371a34140313270984097a387a38493a0738073507375a1a4718471a371637143717031 box27686_21_gram515_run0_eq (box27686_21_gram515_run32_eq)

private def box27686_21_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram515_run32 0 0 3 7 (206297789457) false).map Grid.toRows)
private def box27686_21_gram515_left : Option (Grid 12) := box27686_21_gram515_leftRows.map Grid.ofRows
private theorem box27686_21_gram515_left_eq : splitChild? row27686Orientation.signs box27686_21_gram515_run32 0 0 3 7 (206297789457) false = box27686_21_gram515_left := by decide +kernel

private def box27686_21_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram515_run32 0 0 3 7 (206297789457) true).map Grid.toRows)
private def box27686_21_gram515_right : Option (Grid 12) := box27686_21_gram515_rightRows.map Grid.ofRows
private theorem box27686_21_gram515_right_eq : splitChild? row27686Orientation.signs box27686_21_gram515_run32 0 0 3 7 (206297789457) true = box27686_21_gram515_right := by decide +kernel

private def box27686_21_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram515_left.bind (run row27686Orientation.signs 32 0x86b996b898b696737692763296718621632192a0a940974086b996b861a592a390a39873827381739671a051a6218621a9409740914061a5a67587a390a38793a27382739173817321735073a653765363525371a051a34140313270a940974087a375a390a3879398735273a0735073a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram516_run0 : Option (Grid 12) := box27686_21_gram516_run0Rows.map Grid.ofRows
private theorem box27686_21_gram516_run0_eq : (box27686_21_gram515_left.bind (run row27686Orientation.signs 32 0x86b996b898b696737692763296718621632192a0a940974086b996b861a592a390a39873827381739671a051a6218621a9409740914061a5a67587a390a38793a27382739173817321735073a653765363525371a051a34140313270a940974087a375a390a3879398735273a0735073a3715371437170313270)) = box27686_21_gram516_run0 := by decide +kernel

private def box27686_21_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram516_run0.bind (run row27686Orientation.signs 29 0x86b996b898b696737692763296718621632192a0a940974086b996b861a592a390a39873827381739671a051a6218621a9409740914061a5a675))).map Grid.toRows)
private def box27686_21_gram516_run32 : Option (Grid 12) := box27686_21_gram516_run32Rows.map Grid.ofRows
private theorem box27686_21_gram516_run32_eq : (box27686_21_gram516_run0.bind (run row27686Orientation.signs 29 0x86b996b898b696737692763296718621632192a0a940974086b996b861a592a390a39873827381739671a051a6218621a9409740914061a5a675)) = box27686_21_gram516_run32 := by decide +kernel

private theorem box27686_21_gram516_run : box27686_21_gram515_left.bind (run row27686Orientation.signs 61 0x86b996b898b696737692763296718621632192a0a940974086b996b861a592a390a39873827381739671a051a6218621a9409740914061a5a67587a390a38793a27382739173817321735073a653765363525371a051a34140313270a940974087a375a390a3879398735273a0735073a3715371437170313270) = box27686_21_gram516_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b996b898b696737692763296718621632192a0a940974086b996b861a592a390a39873827381739671a051a6218621a9409740914061a5a67587a390a38793a27382739173817321735073a653765363525371a051a34140313270a940974087a375a390a3879398735273a0735073a3715371437170313270 box27686_21_gram516_run0_eq (box27686_21_gram516_run32_eq)

def box27686_21_gram516 : Tree 12 := .close 61 0x86b996b898b696737692763296718621632192a0a940974086b996b861a592a390a39873827381739671a051a6218621a9409740914061a5a67587a390a38793a27382739173817321735073a653765363525371a051a34140313270a940974087a375a390a3879398735273a0735073a3715371437170313270
private theorem box27686_21_gram516_checked : box27686_21_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram516_run (by decide +kernel)

private def box27686_21_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram515_right.bind (run row27686Orientation.signs 32 0x76a3a693769363727691967196b861a59873917376a2a6218621a9409740914061a5a273827381732173a073a3414031a621327061a5a67587a3a2732173a653635263715371437170313270))).map Grid.toRows)
private def box27686_21_gram517_run0 : Option (Grid 12) := box27686_21_gram517_run0Rows.map Grid.ofRows
private theorem box27686_21_gram517_run0_eq : (box27686_21_gram515_right.bind (run row27686Orientation.signs 32 0x76a3a693769363727691967196b861a59873917376a2a6218621a9409740914061a5a273827381732173a073a3414031a621327061a5a67587a3a2732173a653635263715371437170313270)) = box27686_21_gram517_run0 := by decide +kernel

private def box27686_21_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram517_run0.bind (run row27686Orientation.signs 6 0x76a3a6937693637276919671))).map Grid.toRows)
private def box27686_21_gram517_run32 : Option (Grid 12) := box27686_21_gram517_run32Rows.map Grid.ofRows
private theorem box27686_21_gram517_run32_eq : (box27686_21_gram517_run0.bind (run row27686Orientation.signs 6 0x76a3a6937693637276919671)) = box27686_21_gram517_run32 := by decide +kernel

private theorem box27686_21_gram517_run : box27686_21_gram515_right.bind (run row27686Orientation.signs 38 0x76a3a693769363727691967196b861a59873917376a2a6218621a9409740914061a5a273827381732173a073a3414031a621327061a5a67587a3a2732173a653635263715371437170313270) = box27686_21_gram517_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x76a3a693769363727691967196b861a59873917376a2a6218621a9409740914061a5a273827381732173a073a3414031a621327061a5a67587a3a2732173a653635263715371437170313270 box27686_21_gram517_run0_eq (box27686_21_gram517_run32_eq)

def box27686_21_gram517 : Tree 12 := .close 38 0x76a3a693769363727691967196b861a59873917376a2a6218621a9409740914061a5a273827381732173a073a3414031a621327061a5a67587a3a2732173a653635263715371437170313270
private theorem box27686_21_gram517_checked : box27686_21_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram515_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram517_run (by decide +kernel)

def box27686_21_gram515 : Tree 12 := .split 34 0xa9409740632090a3527360525031a94075a390a352735371a0515031a94075a35371a34140313270984097a387a38493a0738073507375a1a4718471a371637143717031 3 7 (206297789457) box27686_21_gram516 box27686_21_gram517
private theorem box27686_21_gram515_checked : box27686_21_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram511_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram515_run box27686_21_gram515_left_eq box27686_21_gram515_right_eq box27686_21_gram516_checked box27686_21_gram517_checked

def box27686_21_gram511 : Tree 12 := .split 16 0x9840849398a397a387a380a38471a341a031a94084a787a387a1a471a051a341 1 7 (-104969822908417) box27686_21_gram512 box27686_21_gram515
private theorem box27686_21_gram511_checked : box27686_21_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram511_run box27686_21_gram511_left_eq box27686_21_gram511_right_eq box27686_21_gram512_checked box27686_21_gram515_checked

def box27686_21_gram503 : Tree 12 := .split 3 0x507343717031 1 10 (150695091889019) box27686_21_gram504 box27686_21_gram511
theorem box27686_21_gram503_checked : box27686_21_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram502_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram503_run box27686_21_gram503_left_eq box27686_21_gram503_right_eq box27686_21_gram504_checked box27686_21_gram511_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
