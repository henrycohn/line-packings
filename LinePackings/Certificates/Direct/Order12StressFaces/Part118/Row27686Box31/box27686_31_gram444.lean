module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram430_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_31_gram444_run0 : Option (Grid 12) := box27686_31_gram444_run0Rows.map Grid.ofRows
private theorem box27686_31_gram444_run0_eq : (box27686_31_gram430_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_31_gram444_run0 := by decide +kernel

private theorem box27686_31_gram444_run : box27686_31_gram430_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_31_gram444_run0 :=
  box27686_31_gram444_run0_eq

private def box27686_31_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram444_run0 0 0 1 7 (-86448839603444) false).map Grid.toRows)
private def box27686_31_gram444_left : Option (Grid 12) := box27686_31_gram444_leftRows.map Grid.ofRows
private theorem box27686_31_gram444_left_eq : splitChild? row27686Orientation.signs box27686_31_gram444_run0 0 0 1 7 (-86448839603444) false = box27686_31_gram444_left := by decide +kernel

private def box27686_31_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram444_run0 0 0 1 7 (-86448839603444) true).map Grid.toRows)
private def box27686_31_gram444_right : Option (Grid 12) := box27686_31_gram444_rightRows.map Grid.ofRows
private theorem box27686_31_gram444_right_eq : splitChild? row27686Orientation.signs box27686_31_gram444_run0 0 0 1 7 (-86448839603444) true = box27686_31_gram444_right := by decide +kernel

private def box27686_31_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram444_left.bind (run row27686Orientation.signs 20 0x8173874184939840849384719840849384738073985395434031327087a35471a371537143717031))).map Grid.toRows)
private def box27686_31_gram445_run0 : Option (Grid 12) := box27686_31_gram445_run0Rows.map Grid.ofRows
private theorem box27686_31_gram445_run0_eq : (box27686_31_gram444_left.bind (run row27686Orientation.signs 20 0x8173874184939840849384719840849384738073985395434031327087a35471a371537143717031)) = box27686_31_gram445_run0 := by decide +kernel

private theorem box27686_31_gram445_run : box27686_31_gram444_left.bind (run row27686Orientation.signs 20 0x8173874184939840849384719840849384738073985395434031327087a35471a371537143717031) = box27686_31_gram445_run0 :=
  box27686_31_gram445_run0_eq

private def box27686_31_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram445_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram445_left : Option (Grid 12) := box27686_31_gram445_leftRows.map Grid.ofRows
private theorem box27686_31_gram445_left_eq : splitChild? row27686Orientation.signs box27686_31_gram445_run0 0 0 1 10 (108857933793623) false = box27686_31_gram445_left := by decide +kernel

private def box27686_31_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram445_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram445_right : Option (Grid 12) := box27686_31_gram445_rightRows.map Grid.ofRows
private theorem box27686_31_gram445_right_eq : splitChild? row27686Orientation.signs box27686_31_gram445_run0 0 0 1 10 (108857933793623) true = box27686_31_gram445_right := by decide +kernel

private def box27686_31_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram445_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b2735273b753b781b398b1989873917387a19731b794b19491749783817387a153718741817387a175a1))).map Grid.toRows)
private def box27686_31_gram446_run0 : Option (Grid 12) := box27686_31_gram446_run0Rows.map Grid.ofRows
private theorem box27686_31_gram446_run0_eq : (box27686_31_gram445_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b2735273b753b781b398b1989873917387a19731b794b19491749783817387a153718741817387a175a1)) = box27686_31_gram446_run0 := by decide +kernel

private theorem box27686_31_gram446_run : box27686_31_gram445_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b2735273b753b781b398b1989873917387a19731b794b19491749783817387a153718741817387a175a1) = box27686_31_gram446_run0 :=
  box27686_31_gram446_run0_eq

def box27686_31_gram446 : Tree 12 := .close 24 0x52b6b265b573b2735273b753b781b398b1989873917387a19731b794b19491749783817387a153718741817387a175a1
private theorem box27686_31_gram446_checked : box27686_31_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram446_run (by decide +kernel)

private def box27686_31_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram445_right.bind (run row27686Orientation.signs 16 0x8173605284718741503187a35273817354715371a341a67587a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram447_run0 : Option (Grid 12) := box27686_31_gram447_run0Rows.map Grid.ofRows
private theorem box27686_31_gram447_run0_eq : (box27686_31_gram445_right.bind (run row27686Orientation.signs 16 0x8173605284718741503187a35273817354715371a341a67587a375a1a471a371)) = box27686_31_gram447_run0 := by decide +kernel

private theorem box27686_31_gram447_run : box27686_31_gram445_right.bind (run row27686Orientation.signs 16 0x8173605284718741503187a35273817354715371a341a67587a375a1a471a371) = box27686_31_gram447_run0 :=
  box27686_31_gram447_run0_eq

private def box27686_31_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram447_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram447_left : Option (Grid 12) := box27686_31_gram447_leftRows.map Grid.ofRows
private theorem box27686_31_gram447_left_eq : splitChild? row27686Orientation.signs box27686_31_gram447_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram447_left := by decide +kernel

private def box27686_31_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram447_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram447_right : Option (Grid 12) := box27686_31_gram447_rightRows.map Grid.ofRows
private theorem box27686_31_gram447_right_eq : splitChild? row27686Orientation.signs box27686_31_gram447_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram447_right := by decide +kernel

private def box27686_31_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram447_left.bind (run row27686Orientation.signs 32 0x529696a59574a6939783956287a1a94096b898738173635287a196a187419731862161a5917492a390a39783a2738273527381732173a653635287413270a940632087a38493a98352738173a073a37153714371874170313270))).map Grid.toRows)
private def box27686_31_gram448_run0 : Option (Grid 12) := box27686_31_gram448_run0Rows.map Grid.ofRows
private theorem box27686_31_gram448_run0_eq : (box27686_31_gram447_left.bind (run row27686Orientation.signs 32 0x529696a59574a6939783956287a1a94096b898738173635287a196a187419731862161a5917492a390a39783a2738273527381732173a653635287413270a940632087a38493a98352738173a073a37153714371874170313270)) = box27686_31_gram448_run0 := by decide +kernel

private def box27686_31_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram448_run0.bind (run row27686Orientation.signs 13 0x529696a59574a6939783956287a1a94096b898738173635287a1))).map Grid.toRows)
private def box27686_31_gram448_run32 : Option (Grid 12) := box27686_31_gram448_run32Rows.map Grid.ofRows
private theorem box27686_31_gram448_run32_eq : (box27686_31_gram448_run0.bind (run row27686Orientation.signs 13 0x529696a59574a6939783956287a1a94096b898738173635287a1)) = box27686_31_gram448_run32 := by decide +kernel

private theorem box27686_31_gram448_run : box27686_31_gram447_left.bind (run row27686Orientation.signs 45 0x529696a59574a6939783956287a1a94096b898738173635287a196a187419731862161a5917492a390a39783a2738273527381732173a653635287413270a940632087a38493a98352738173a073a37153714371874170313270) = box27686_31_gram448_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x529696a59574a6939783956287a1a94096b898738173635287a196a187419731862161a5917492a390a39783a2738273527381732173a653635287413270a940632087a38493a98352738173a073a37153714371874170313270 box27686_31_gram448_run0_eq (box27686_31_gram448_run32_eq)

def box27686_31_gram448 : Tree 12 := .close 45 0x529696a59574a6939783956287a1a94096b898738173635287a196a187419731862161a5917492a390a39783a2738273527381732173a653635287413270a940632087a38493a98352738173a073a37153714371874170313270
private theorem box27686_31_gram448_checked : box27686_31_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram447_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram448_run (by decide +kernel)

private def box27686_31_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram447_right.bind (run row27686Orientation.signs 32 0x873287a1826186b961a996b896a561a5957491749783987395738173a653635287a196a1874197318621a94061a5917490a397838273527381732173a65363528471874140313270a940632087a38493a98352738173a07384a1a3714371874170313270))).map Grid.toRows)
private def box27686_31_gram449_run0 : Option (Grid 12) := box27686_31_gram449_run0Rows.map Grid.ofRows
private theorem box27686_31_gram449_run0_eq : (box27686_31_gram447_right.bind (run row27686Orientation.signs 32 0x873287a1826186b961a996b896a561a5957491749783987395738173a653635287a196a1874197318621a94061a5917490a397838273527381732173a65363528471874140313270a940632087a38493a98352738173a07384a1a3714371874170313270)) = box27686_31_gram449_run0 := by decide +kernel

private def box27686_31_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram449_run0.bind (run row27686Orientation.signs 18 0x873287a1826186b961a996b896a561a5957491749783987395738173a653635287a196a1))).map Grid.toRows)
private def box27686_31_gram449_run32 : Option (Grid 12) := box27686_31_gram449_run32Rows.map Grid.ofRows
private theorem box27686_31_gram449_run32_eq : (box27686_31_gram449_run0.bind (run row27686Orientation.signs 18 0x873287a1826186b961a996b896a561a5957491749783987395738173a653635287a196a1)) = box27686_31_gram449_run32 := by decide +kernel

private theorem box27686_31_gram449_run : box27686_31_gram447_right.bind (run row27686Orientation.signs 50 0x873287a1826186b961a996b896a561a5957491749783987395738173a653635287a196a1874197318621a94061a5917490a397838273527381732173a65363528471874140313270a940632087a38493a98352738173a07384a1a3714371874170313270) = box27686_31_gram449_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x873287a1826186b961a996b896a561a5957491749783987395738173a653635287a196a1874197318621a94061a5917490a397838273527381732173a65363528471874140313270a940632087a38493a98352738173a07384a1a3714371874170313270 box27686_31_gram449_run0_eq (box27686_31_gram449_run32_eq)

def box27686_31_gram449 : Tree 12 := .close 50 0x873287a1826186b961a996b896a561a5957491749783987395738173a653635287a196a1874197318621a94061a5917490a397838273527381732173a65363528471874140313270a940632087a38493a98352738173a07384a1a3714371874170313270
private theorem box27686_31_gram449_checked : box27686_31_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram447_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram449_run (by decide +kernel)

def box27686_31_gram447 : Tree 12 := .split 16 0x8173605284718741503187a35273817354715371a341a67587a375a1a471a371 3 7 (-7054349415458) box27686_31_gram448 box27686_31_gram449
private theorem box27686_31_gram447_checked : box27686_31_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram445_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram447_run box27686_31_gram447_left_eq box27686_31_gram447_right_eq box27686_31_gram448_checked box27686_31_gram449_checked

def box27686_31_gram445 : Tree 12 := .split 20 0x8173874184939840849384719840849384738073985395434031327087a35471a371537143717031 1 10 (108857933793623) box27686_31_gram446 box27686_31_gram447
private theorem box27686_31_gram445_checked : box27686_31_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram444_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram445_run box27686_31_gram445_left_eq box27686_31_gram445_right_eq box27686_31_gram446_checked box27686_31_gram447_checked

private def box27686_31_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram444_right.bind (run row27686Orientation.signs 8 0x21734031327087a3a371537143717031))).map Grid.toRows)
private def box27686_31_gram450_run0 : Option (Grid 12) := box27686_31_gram450_run0Rows.map Grid.ofRows
private theorem box27686_31_gram450_run0_eq : (box27686_31_gram444_right.bind (run row27686Orientation.signs 8 0x21734031327087a3a371537143717031)) = box27686_31_gram450_run0 := by decide +kernel

private theorem box27686_31_gram450_run : box27686_31_gram444_right.bind (run row27686Orientation.signs 8 0x21734031327087a3a371537143717031) = box27686_31_gram450_run0 :=
  box27686_31_gram450_run0_eq

private def box27686_31_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram450_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram450_left : Option (Grid 12) := box27686_31_gram450_leftRows.map Grid.ofRows
private theorem box27686_31_gram450_left_eq : splitChild? row27686Orientation.signs box27686_31_gram450_run0 0 0 1 10 (108857933793623) false = box27686_31_gram450_left := by decide +kernel

private def box27686_31_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram450_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram450_right : Option (Grid 12) := box27686_31_gram450_rightRows.map Grid.ofRows
private theorem box27686_31_gram450_right_eq : splitChild? row27686Orientation.signs box27686_31_gram450_run0 0 0 1 10 (108857933793623) true = box27686_31_gram450_right := by decide +kernel

private def box27686_31_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram450_left.bind (run row27686Orientation.signs 32 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731862186b996b895749174978398739573857382739173817387a196a19731862186b996b89174978398738273817387a196a1874197318621917497838273817387a1874161a58493a9838173a653635287a184a1a9409840632052738173605287a1847154715371a67587a3847352738173a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram451_run0 : Option (Grid 12) := box27686_31_gram451_run0Rows.map Grid.ofRows
private theorem box27686_31_gram451_run0_eq : (box27686_31_gram450_left.bind (run row27686Orientation.signs 32 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731862186b996b895749174978398739573857382739173817387a196a19731862186b996b89174978398738273817387a196a1874197318621917497838273817387a1874161a58493a9838173a653635287a184a1a9409840632052738173605287a1847154715371a67587a3847352738173a0738073507387a175a1a471a371)) = box27686_31_gram451_run0 := by decide +kernel

private def box27686_31_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram451_run0.bind (run row27686Orientation.signs 32 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731862186b996b895749174978398739573857382739173817387a196a19731862186b996b89174978398738273817387a196a18741973186219174978382738173))).map Grid.toRows)
private def box27686_31_gram451_run32 : Option (Grid 12) := box27686_31_gram451_run32Rows.map Grid.ofRows
private theorem box27686_31_gram451_run32_eq : (box27686_31_gram451_run0.bind (run row27686Orientation.signs 32 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731862186b996b895749174978398739573857382739173817387a196a19731862186b996b89174978398738273817387a196a18741973186219174978382738173)) = box27686_31_gram451_run32 := by decide +kernel

private def box27686_31_gram451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram451_run32.bind (run row27686Orientation.signs 13 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731))).map Grid.toRows)
private def box27686_31_gram451_run64 : Option (Grid 12) := box27686_31_gram451_run64Rows.map Grid.ofRows
private theorem box27686_31_gram451_run64_eq : (box27686_31_gram451_run32.bind (run row27686Orientation.signs 13 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731)) = box27686_31_gram451_run64 := by decide +kernel

private theorem box27686_31_gram451_run : box27686_31_gram450_left.bind (run row27686Orientation.signs 77 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731862186b996b895749174978398739573857382739173817387a196a19731862186b996b89174978398738273817387a196a1874197318621917497838273817387a1874161a58493a9838173a653635287a184a1a9409840632052738173605287a1847154715371a67587a3847352738173a0738073507387a175a1a471a371) = box27686_31_gram451_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731862186b996b895749174978398739573857382739173817387a196a19731862186b996b89174978398738273817387a196a1874197318621917497838273817387a1874161a58493a9838173a653635287a184a1a9409840632052738173605287a1847154715371a67587a3847352738173a0738073507387a175a1a471a371 box27686_31_gram451_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731862186b996b895749174978398739573857382739173817387a196a19731862186b996b89174978398738273817387a196a18741973186219174978382738173 box27686_31_gram451_run32_eq (box27686_31_gram451_run64_eq))

def box27686_31_gram451 : Tree 12 := .close 77 0x763276a1a69163a961a996b863a5a695a685987387a1a9419731862186b996b895749174978398739573857382739173817387a196a19731862186b996b89174978398738273817387a196a1874197318621917497838273817387a1874161a58493a9838173a653635287a184a1a9409840632052738173605287a1847154715371a67587a3847352738173a0738073507387a175a1a471a371
private theorem box27686_31_gram451_checked : box27686_31_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram450_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram451_run (by decide +kernel)

private def box27686_31_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram450_right.bind (run row27686Orientation.signs 16 0x9840807384716320817360525471537184a787a35273507387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram452_run0 : Option (Grid 12) := box27686_31_gram452_run0Rows.map Grid.ofRows
private theorem box27686_31_gram452_run0_eq : (box27686_31_gram450_right.bind (run row27686Orientation.signs 16 0x9840807384716320817360525471537184a787a35273507387a175a1a471a371)) = box27686_31_gram452_run0 := by decide +kernel

private theorem box27686_31_gram452_run : box27686_31_gram450_right.bind (run row27686Orientation.signs 16 0x9840807384716320817360525471537184a787a35273507387a175a1a471a371) = box27686_31_gram452_run0 :=
  box27686_31_gram452_run0_eq

private def box27686_31_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram452_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram452_left : Option (Grid 12) := box27686_31_gram452_leftRows.map Grid.ofRows
private theorem box27686_31_gram452_left_eq : splitChild? row27686Orientation.signs box27686_31_gram452_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram452_left := by decide +kernel

private def box27686_31_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram452_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram452_right : Option (Grid 12) := box27686_31_gram452_rightRows.map Grid.ofRows
private theorem box27686_31_gram452_right_eq : splitChild? row27686Orientation.signs box27686_31_gram452_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram452_right := by decide +kernel

private def box27686_31_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram452_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a693857395626352321086b996b88621984086b996b861a596a392a3a273827352732173a653635287a196a18471637186219840321061a5a67582735273817321738073a6536352763287a18471a9403210957490a39783527381732173635240313270a94087a38493a9835273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram453_run0 : Option (Grid 12) := box27686_31_gram453_run0Rows.map Grid.ofRows
private theorem box27686_31_gram453_run0_eq : (box27686_31_gram452_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a693857395626352321086b996b88621984086b996b861a596a392a3a273827352732173a653635287a196a18471637186219840321061a5a67582735273817321738073a6536352763287a18471a9403210957490a39783527381732173635240313270a94087a38493a9835273a0739143a3715371437170313270)) = box27686_31_gram453_run0 := by decide +kernel

private def box27686_31_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram453_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a693857395626352321086b996b88621984086b996b861a596a392a3a273827352732173a653635287a196a18471637186219840321061a5a6758273))).map Grid.toRows)
private def box27686_31_gram453_run32 : Option (Grid 12) := box27686_31_gram453_run32Rows.map Grid.ofRows
private theorem box27686_31_gram453_run32_eq : (box27686_31_gram453_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a693857395626352321086b996b88621984086b996b861a596a392a3a273827352732173a653635287a196a18471637186219840321061a5a6758273)) = box27686_31_gram453_run32 := by decide +kernel

private def box27686_31_gram453_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram453_run32.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_31_gram453_run64 : Option (Grid 12) := box27686_31_gram453_run64Rows.map Grid.ofRows
private theorem box27686_31_gram453_run64_eq : (box27686_31_gram453_run32.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_31_gram453_run64 := by decide +kernel

private theorem box27686_31_gram453_run : box27686_31_gram452_left.bind (run row27686Orientation.signs 65 0x98b696a586a5a693857395626352321086b996b88621984086b996b861a596a392a3a273827352732173a653635287a196a18471637186219840321061a5a67582735273817321738073a6536352763287a18471a9403210957490a39783527381732173635240313270a94087a38493a9835273a0739143a3715371437170313270) = box27686_31_gram453_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x98b696a586a5a693857395626352321086b996b88621984086b996b861a596a392a3a273827352732173a653635287a196a18471637186219840321061a5a67582735273817321738073a6536352763287a18471a9403210957490a39783527381732173635240313270a94087a38493a9835273a0739143a3715371437170313270 box27686_31_gram453_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x98b696a586a5a693857395626352321086b996b88621984086b996b861a596a392a3a273827352732173a653635287a196a18471637186219840321061a5a6758273 box27686_31_gram453_run32_eq (box27686_31_gram453_run64_eq))

def box27686_31_gram453 : Tree 12 := .close 65 0x98b696a586a5a693857395626352321086b996b88621984086b996b861a596a392a3a273827352732173a653635287a196a18471637186219840321061a5a67582735273817321738073a6536352763287a18471a9403210957490a39783527381732173635240313270a94087a38493a9835273a0739143a3715371437170313270
private theorem box27686_31_gram453_checked : box27686_31_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram452_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram453_run (by decide +kernel)

private def box27686_31_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram452_right.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296b892a3862186b996b861a596a3a653635296a18621a9409840321061a5a675917490a39783a27382735273817321738073a65363528471874140313270a94087a38493a98352738173a073a3716371437170313270))).map Grid.toRows)
private def box27686_31_gram454_run0 : Option (Grid 12) := box27686_31_gram454_run0Rows.map Grid.ofRows
private theorem box27686_31_gram454_run0_eq : (box27686_31_gram452_right.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296b892a3862186b996b861a596a3a653635296a18621a9409840321061a5a675917490a39783a27382735273817321738073a65363528471874140313270a94087a38493a98352738173a073a3716371437170313270)) = box27686_31_gram454_run0 := by decide +kernel

private def box27686_31_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram454_run0.bind (run row27686Orientation.signs 16 0xa9659574a6939753956296b892a3862186b996b861a596a3a653635296a18621))).map Grid.toRows)
private def box27686_31_gram454_run32 : Option (Grid 12) := box27686_31_gram454_run32Rows.map Grid.ofRows
private theorem box27686_31_gram454_run32_eq : (box27686_31_gram454_run0.bind (run row27686Orientation.signs 16 0xa9659574a6939753956296b892a3862186b996b861a596a3a653635296a18621)) = box27686_31_gram454_run32 := by decide +kernel

private theorem box27686_31_gram454_run : box27686_31_gram452_right.bind (run row27686Orientation.signs 48 0xa9659574a6939753956296b892a3862186b996b861a596a3a653635296a18621a9409840321061a5a675917490a39783a27382735273817321738073a65363528471874140313270a94087a38493a98352738173a073a3716371437170313270) = box27686_31_gram454_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa9659574a6939753956296b892a3862186b996b861a596a3a653635296a18621a9409840321061a5a675917490a39783a27382735273817321738073a65363528471874140313270a94087a38493a98352738173a073a3716371437170313270 box27686_31_gram454_run0_eq (box27686_31_gram454_run32_eq)

def box27686_31_gram454 : Tree 12 := .close 48 0xa9659574a6939753956296b892a3862186b996b861a596a3a653635296a18621a9409840321061a5a675917490a39783a27382735273817321738073a65363528471874140313270a94087a38493a98352738173a073a3716371437170313270
private theorem box27686_31_gram454_checked : box27686_31_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram452_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram454_run (by decide +kernel)

def box27686_31_gram452 : Tree 12 := .split 16 0x9840807384716320817360525471537184a787a35273507387a175a1a471a371 3 7 (-7054349415458) box27686_31_gram453 box27686_31_gram454
private theorem box27686_31_gram452_checked : box27686_31_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram450_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram452_run box27686_31_gram452_left_eq box27686_31_gram452_right_eq box27686_31_gram453_checked box27686_31_gram454_checked

def box27686_31_gram450 : Tree 12 := .split 8 0x21734031327087a3a371537143717031 1 10 (108857933793623) box27686_31_gram451 box27686_31_gram452
private theorem box27686_31_gram450_checked : box27686_31_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram444_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram450_run box27686_31_gram450_left_eq box27686_31_gram450_right_eq box27686_31_gram451_checked box27686_31_gram452_checked

def box27686_31_gram444 : Tree 12 := .split 2 0x92303270 1 7 (-86448839603444) box27686_31_gram445 box27686_31_gram450
theorem box27686_31_gram444_checked : box27686_31_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram430_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram444_run box27686_31_gram444_left_eq box27686_31_gram444_right_eq box27686_31_gram445_checked box27686_31_gram450_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
