module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram439_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371))).map Grid.toRows)
private def box27686_30_gram451_run0 : Option (Grid 12) := box27686_30_gram451_run0Rows.map Grid.ofRows
private theorem box27686_30_gram451_run0_eq : (box27686_30_gram439_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371)) = box27686_30_gram451_run0 := by decide +kernel

private theorem box27686_30_gram451_run : box27686_30_gram439_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371) = box27686_30_gram451_run0 :=
  box27686_30_gram451_run0_eq

private def box27686_30_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram451_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram451_left : Option (Grid 12) := box27686_30_gram451_leftRows.map Grid.ofRows
private theorem box27686_30_gram451_left_eq : splitChild? row27686Orientation.signs box27686_30_gram451_run0 0 0 3 7 (10076956707081) false = box27686_30_gram451_left := by decide +kernel

private def box27686_30_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram451_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram451_right : Option (Grid 12) := box27686_30_gram451_rightRows.map Grid.ofRows
private theorem box27686_30_gram451_right_eq : splitChild? row27686Orientation.signs box27686_30_gram451_run0 0 0 3 7 (10076956707081) true = box27686_30_gram451_right := by decide +kernel

private def box27686_30_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram451_left.bind (run row27686Orientation.signs 6 0x923087a39143437170313270))).map Grid.toRows)
private def box27686_30_gram452_run0 : Option (Grid 12) := box27686_30_gram452_run0Rows.map Grid.ofRows
private theorem box27686_30_gram452_run0_eq : (box27686_30_gram451_left.bind (run row27686Orientation.signs 6 0x923087a39143437170313270)) = box27686_30_gram452_run0 := by decide +kernel

private theorem box27686_30_gram452_run : box27686_30_gram451_left.bind (run row27686Orientation.signs 6 0x923087a39143437170313270) = box27686_30_gram452_run0 :=
  box27686_30_gram452_run0_eq

private def box27686_30_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram452_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram452_left : Option (Grid 12) := box27686_30_gram452_leftRows.map Grid.ofRows
private theorem box27686_30_gram452_left_eq : splitChild? row27686Orientation.signs box27686_30_gram452_run0 0 0 1 10 (108467895340888) false = box27686_30_gram452_left := by decide +kernel

private def box27686_30_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram452_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram452_right : Option (Grid 12) := box27686_30_gram452_rightRows.map Grid.ofRows
private theorem box27686_30_gram452_right_eq : splitChild? row27686Orientation.signs box27686_30_gram452_run0 0 0 1 10 (108467895340888) true = box27686_30_gram452_right := by decide +kernel

private def box27686_30_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram452_left.bind (run row27686Orientation.signs 25 0x817387a1917497839173817387a19783817387a198408173807387a184a184718473817387a1a34198108173807387a1a471))).map Grid.toRows)
private def box27686_30_gram453_run0 : Option (Grid 12) := box27686_30_gram453_run0Rows.map Grid.ofRows
private theorem box27686_30_gram453_run0_eq : (box27686_30_gram452_left.bind (run row27686Orientation.signs 25 0x817387a1917497839173817387a19783817387a198408173807387a184a184718473817387a1a34198108173807387a1a471)) = box27686_30_gram453_run0 := by decide +kernel

private theorem box27686_30_gram453_run : box27686_30_gram452_left.bind (run row27686Orientation.signs 25 0x817387a1917497839173817387a19783817387a198408173807387a184a184718473817387a1a34198108173807387a1a471) = box27686_30_gram453_run0 :=
  box27686_30_gram453_run0_eq

private def box27686_30_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram453_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram453_left : Option (Grid 12) := box27686_30_gram453_leftRows.map Grid.ofRows
private theorem box27686_30_gram453_left_eq : splitChild? row27686Orientation.signs box27686_30_gram453_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram453_left := by decide +kernel

private def box27686_30_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram453_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram453_right : Option (Grid 12) := box27686_30_gram453_rightRows.map Grid.ofRows
private theorem box27686_30_gram453_right_eq : splitChild? row27686Orientation.signs box27686_30_gram453_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram453_right := by decide +kernel

private def box27686_30_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram453_left.bind (run row27686Orientation.signs 19 0x91749783917397a187a1819098109174a9839783908398739173807387a18091a37197417031))).map Grid.toRows)
private def box27686_30_gram454_run0 : Option (Grid 12) := box27686_30_gram454_run0Rows.map Grid.ofRows
private theorem box27686_30_gram454_run0_eq : (box27686_30_gram453_left.bind (run row27686Orientation.signs 19 0x91749783917397a187a1819098109174a9839783908398739173807387a18091a37197417031)) = box27686_30_gram454_run0 := by decide +kernel

private theorem box27686_30_gram454_run : box27686_30_gram453_left.bind (run row27686Orientation.signs 19 0x91749783917397a187a1819098109174a9839783908398739173807387a18091a37197417031) = box27686_30_gram454_run0 :=
  box27686_30_gram454_run0_eq

def box27686_30_gram454 : Tree 12 := .close 19 0x91749783917397a187a1819098109174a9839783908398739173807387a18091a37197417031
private theorem box27686_30_gram454_checked : box27686_30_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram453_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram454_run (by decide +kernel)

private def box27686_30_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram453_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b794b1849873817387a18471874197319174b19397835273817387a1537187413270b39884939873817375a1437197417031))).map Grid.toRows)
private def box27686_30_gram455_run0 : Option (Grid 12) := box27686_30_gram455_run0Rows.map Grid.ofRows
private theorem box27686_30_gram455_run0_eq : (box27686_30_gram453_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b794b1849873817387a18471874197319174b19397835273817387a1537187413270b39884939873817375a1437197417031)) = box27686_30_gram455_run0 := by decide +kernel

private theorem box27686_30_gram455_run : box27686_30_gram453_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b794b1849873817387a18471874197319174b19397835273817387a1537187413270b39884939873817375a1437197417031) = box27686_30_gram455_run0 :=
  box27686_30_gram455_run0_eq

def box27686_30_gram455 : Tree 12 := .close 32 0x52b6b573b273b753b781b398b198b794b1849873817387a18471874197319174b19397835273817387a1537187413270b39884939873817375a1437197417031
private theorem box27686_30_gram455_checked : box27686_30_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram453_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram455_run (by decide +kernel)

def box27686_30_gram453 : Tree 12 := .split 25 0x817387a1917497839173817387a19783817387a198408173807387a184a184718473817387a1a34198108173807387a1a471 1 7 (-86013174373093) box27686_30_gram454 box27686_30_gram455
private theorem box27686_30_gram453_checked : box27686_30_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram452_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram453_run box27686_30_gram453_left_eq box27686_30_gram453_right_eq box27686_30_gram454_checked box27686_30_gram455_checked

private def box27686_30_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram452_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_30_gram456_run0 : Option (Grid 12) := box27686_30_gram456_run0Rows.map Grid.ofRows
private theorem box27686_30_gram456_run0_eq : (box27686_30_gram452_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_30_gram456_run0 := by decide +kernel

private theorem box27686_30_gram456_run : box27686_30_gram452_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_30_gram456_run0 :=
  box27686_30_gram456_run0_eq

private def box27686_30_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram456_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram456_left : Option (Grid 12) := box27686_30_gram456_leftRows.map Grid.ofRows
private theorem box27686_30_gram456_left_eq : splitChild? row27686Orientation.signs box27686_30_gram456_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram456_left := by decide +kernel

private def box27686_30_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram456_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram456_right : Option (Grid 12) := box27686_30_gram456_rightRows.map Grid.ofRows
private theorem box27686_30_gram456_right_eq : splitChild? row27686Orientation.signs box27686_30_gram456_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram456_right := by decide +kernel

private def box27686_30_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram456_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b398b198b785b265917497839873b5738573817387a1b78187419731b398b198b794917498a39783817387a184a18741a94090a3b1938173a091857184718741a940b39891748493a983978398739173817384718741974087a390a38493a983978352738173a0735371a341973140313270a940981087a380a3a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram457_run0 : Option (Grid 12) := box27686_30_gram457_run0Rows.map Grid.ofRows
private theorem box27686_30_gram457_run0_eq : (box27686_30_gram456_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b398b198b785b265917497839873b5738573817387a1b78187419731b398b198b794917498a39783817387a184a18741a94090a3b1938173a091857184718741a940b39891748493a983978398739173817384718741974087a390a38493a983978352738173a0735371a341973140313270a940981087a380a3a0738073914387a175a1a471a37143717031)) = box27686_30_gram457_run0 := by decide +kernel

private def box27686_30_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram457_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b398b198b785b265917497839873b5738573817387a1b78187419731b398b198b794917498a39783817387a184a18741a94090a3b1938173a091857184718741a940b39891748493a9839783))).map Grid.toRows)
private def box27686_30_gram457_run32 : Option (Grid 12) := box27686_30_gram457_run32Rows.map Grid.ofRows
private theorem box27686_30_gram457_run32_eq : (box27686_30_gram457_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b398b198b785b265917497839873b5738573817387a1b78187419731b398b198b794917498a39783817387a184a18741a94090a3b1938173a091857184718741a940b39891748493a9839783)) = box27686_30_gram457_run32 := by decide +kernel

private def box27686_30_gram457_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram457_run32.bind (run row27686Orientation.signs 12 0x52b6b573b273b732b7818741b398b198b785b26591749783))).map Grid.toRows)
private def box27686_30_gram457_run64 : Option (Grid 12) := box27686_30_gram457_run64Rows.map Grid.ofRows
private theorem box27686_30_gram457_run64_eq : (box27686_30_gram457_run32.bind (run row27686Orientation.signs 12 0x52b6b573b273b732b7818741b398b198b785b26591749783)) = box27686_30_gram457_run64 := by decide +kernel

private theorem box27686_30_gram457_run : box27686_30_gram456_left.bind (run row27686Orientation.signs 76 0x52b6b573b273b732b7818741b398b198b785b265917497839873b5738573817387a1b78187419731b398b198b794917498a39783817387a184a18741a94090a3b1938173a091857184718741a940b39891748493a983978398739173817384718741974087a390a38493a983978352738173a0735371a341973140313270a940981087a380a3a0738073914387a175a1a471a37143717031) = box27686_30_gram457_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x52b6b573b273b732b7818741b398b198b785b265917497839873b5738573817387a1b78187419731b398b198b794917498a39783817387a184a18741a94090a3b1938173a091857184718741a940b39891748493a983978398739173817384718741974087a390a38493a983978352738173a0735371a341973140313270a940981087a380a3a0738073914387a175a1a471a37143717031 box27686_30_gram457_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x52b6b573b273b732b7818741b398b198b785b265917497839873b5738573817387a1b78187419731b398b198b794917498a39783817387a184a18741a94090a3b1938173a091857184718741a940b39891748493a9839783 box27686_30_gram457_run32_eq (box27686_30_gram457_run64_eq))

def box27686_30_gram457 : Tree 12 := .close 76 0x52b6b573b273b732b7818741b398b198b785b265917497839873b5738573817387a1b78187419731b398b198b794917498a39783817387a184a18741a94090a3b1938173a091857184718741a940b39891748493a983978398739173817384718741974087a390a38493a983978352738173a0735371a341973140313270a940981087a380a3a0738073914387a175a1a471a37143717031
private theorem box27686_30_gram457_checked : box27686_30_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram456_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram457_run (by decide +kernel)

private def box27686_30_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram456_right.bind (run row27686Orientation.signs 28 0x87416320849360525031a940984052738173a07380738471547153714031327084a764a5a67587a387a175a154a1a471a371637143717031))).map Grid.toRows)
private def box27686_30_gram458_run0 : Option (Grid 12) := box27686_30_gram458_run0Rows.map Grid.ofRows
private theorem box27686_30_gram458_run0_eq : (box27686_30_gram456_right.bind (run row27686Orientation.signs 28 0x87416320849360525031a940984052738173a07380738471547153714031327084a764a5a67587a387a175a154a1a471a371637143717031)) = box27686_30_gram458_run0 := by decide +kernel

private theorem box27686_30_gram458_run : box27686_30_gram456_right.bind (run row27686Orientation.signs 28 0x87416320849360525031a940984052738173a07380738471547153714031327084a764a5a67587a387a175a154a1a471a371637143717031) = box27686_30_gram458_run0 :=
  box27686_30_gram458_run0_eq

private def box27686_30_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram458_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram458_left : Option (Grid 12) := box27686_30_gram458_leftRows.map Grid.ofRows
private theorem box27686_30_gram458_left_eq : splitChild? row27686Orientation.signs box27686_30_gram458_run0 0 0 3 7 (4211157207408) false = box27686_30_gram458_left := by decide +kernel

private def box27686_30_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram458_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram458_right : Option (Grid 12) := box27686_30_gram458_rightRows.map Grid.ofRows
private theorem box27686_30_gram458_right_eq : splitChild? row27686Orientation.signs box27686_30_gram458_run0 0 0 3 7 (4211157207408) true = box27686_30_gram458_right := by decide +kernel

private def box27686_30_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram458_left.bind (run row27686Orientation.signs 32 0x906490a36493a9836492a38260729681768164814281826186b963b996b8b39896a561a5957498a396a392a3978395738173a653635287a196718471874197318621a940984061a5917490a39783a27382735273817321738073a6537653635287414031327087a38493a98352738173a073a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram459_run0 : Option (Grid 12) := box27686_30_gram459_run0Rows.map Grid.ofRows
private theorem box27686_30_gram459_run0_eq : (box27686_30_gram458_left.bind (run row27686Orientation.signs 32 0x906490a36493a9836492a38260729681768164814281826186b963b996b8b39896a561a5957498a396a392a3978395738173a653635287a196718471874197318621a940984061a5917490a39783a27382735273817321738073a6537653635287414031327087a38493a98352738173a073a3715371437170313270)) = box27686_30_gram459_run0 := by decide +kernel

private def box27686_30_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram459_run0.bind (run row27686Orientation.signs 30 0x906490a36493a9836492a38260729681768164814281826186b963b996b8b39896a561a5957498a396a392a3978395738173a653635287a196718471))).map Grid.toRows)
private def box27686_30_gram459_run32 : Option (Grid 12) := box27686_30_gram459_run32Rows.map Grid.ofRows
private theorem box27686_30_gram459_run32_eq : (box27686_30_gram459_run0.bind (run row27686Orientation.signs 30 0x906490a36493a9836492a38260729681768164814281826186b963b996b8b39896a561a5957498a396a392a3978395738173a653635287a196718471)) = box27686_30_gram459_run32 := by decide +kernel

private theorem box27686_30_gram459_run : box27686_30_gram458_left.bind (run row27686Orientation.signs 62 0x906490a36493a9836492a38260729681768164814281826186b963b996b8b39896a561a5957498a396a392a3978395738173a653635287a196718471874197318621a940984061a5917490a39783a27382735273817321738073a6537653635287414031327087a38493a98352738173a073a3715371437170313270) = box27686_30_gram459_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x906490a36493a9836492a38260729681768164814281826186b963b996b8b39896a561a5957498a396a392a3978395738173a653635287a196718471874197318621a940984061a5917490a39783a27382735273817321738073a6537653635287414031327087a38493a98352738173a073a3715371437170313270 box27686_30_gram459_run0_eq (box27686_30_gram459_run32_eq)

def box27686_30_gram459 : Tree 12 := .close 62 0x906490a36493a9836492a38260729681768164814281826186b963b996b8b39896a561a5957498a396a392a3978395738173a653635287a196718471874197318621a940984061a5917490a39783a27382735273817321738073a6537653635287414031327087a38493a98352738173a073a3715371437170313270
private theorem box27686_30_gram459_checked : box27686_30_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram458_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram459_run (by decide +kernel)

private def box27686_30_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram458_right.bind (run row27686Orientation.signs 32 0x8261619086b961a960a996b898b696a561a59574917498a390a39783957382738173a6536352605287a19671874197318621a94096b861a5917498a390a397838273527381732173a653765363528741403186213270a940984061a587a382a390a38493a983a2738273527381732173a0738073a6536352a371437170313270))).map Grid.toRows)
private def box27686_30_gram460_run0 : Option (Grid 12) := box27686_30_gram460_run0Rows.map Grid.ofRows
private theorem box27686_30_gram460_run0_eq : (box27686_30_gram458_right.bind (run row27686Orientation.signs 32 0x8261619086b961a960a996b898b696a561a59574917498a390a39783957382738173a6536352605287a19671874197318621a94096b861a5917498a390a397838273527381732173a653765363528741403186213270a940984061a587a382a390a38493a983a2738273527381732173a0738073a6536352a371437170313270)) = box27686_30_gram460_run0 := by decide +kernel

private def box27686_30_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram460_run0.bind (run row27686Orientation.signs 32 0x8261619086b961a960a996b898b696a561a59574917498a390a39783957382738173a6536352605287a19671874197318621a94096b861a5917498a390a39783))).map Grid.toRows)
private def box27686_30_gram460_run32 : Option (Grid 12) := box27686_30_gram460_run32Rows.map Grid.ofRows
private theorem box27686_30_gram460_run32_eq : (box27686_30_gram460_run0.bind (run row27686Orientation.signs 32 0x8261619086b961a960a996b898b696a561a59574917498a390a39783957382738173a6536352605287a19671874197318621a94096b861a5917498a390a39783)) = box27686_30_gram460_run32 := by decide +kernel

private theorem box27686_30_gram460_run : box27686_30_gram458_right.bind (run row27686Orientation.signs 64 0x8261619086b961a960a996b898b696a561a59574917498a390a39783957382738173a6536352605287a19671874197318621a94096b861a5917498a390a397838273527381732173a653765363528741403186213270a940984061a587a382a390a38493a983a2738273527381732173a0738073a6536352a371437170313270) = box27686_30_gram460_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x8261619086b961a960a996b898b696a561a59574917498a390a39783957382738173a6536352605287a19671874197318621a94096b861a5917498a390a397838273527381732173a653765363528741403186213270a940984061a587a382a390a38493a983a2738273527381732173a0738073a6536352a371437170313270 box27686_30_gram460_run0_eq (box27686_30_gram460_run32_eq)

def box27686_30_gram460 : Tree 12 := .close 64 0x8261619086b961a960a996b898b696a561a59574917498a390a39783957382738173a6536352605287a19671874197318621a94096b861a5917498a390a397838273527381732173a653765363528741403186213270a940984061a587a382a390a38493a983a2738273527381732173a0738073a6536352a371437170313270
private theorem box27686_30_gram460_checked : box27686_30_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram458_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram460_run (by decide +kernel)

def box27686_30_gram458 : Tree 12 := .split 28 0x87416320849360525031a940984052738173a07380738471547153714031327084a764a5a67587a387a175a154a1a471a371637143717031 3 7 (4211157207408) box27686_30_gram459 box27686_30_gram460
private theorem box27686_30_gram458_checked : box27686_30_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram456_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram458_run box27686_30_gram458_left_eq box27686_30_gram458_right_eq box27686_30_gram459_checked box27686_30_gram460_checked

def box27686_30_gram456 : Tree 12 := .split 2 0xa341a471 1 7 (-86013174373093) box27686_30_gram457 box27686_30_gram458
private theorem box27686_30_gram456_checked : box27686_30_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram452_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram456_run box27686_30_gram456_left_eq box27686_30_gram456_right_eq box27686_30_gram457_checked box27686_30_gram458_checked

def box27686_30_gram452 : Tree 12 := .split 6 0x923087a39143437170313270 1 10 (108467895340888) box27686_30_gram453 box27686_30_gram456
private theorem box27686_30_gram452_checked : box27686_30_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram451_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram452_run box27686_30_gram452_left_eq box27686_30_gram452_right_eq box27686_30_gram453_checked box27686_30_gram456_checked

private def box27686_30_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram451_right.bind (run row27686Orientation.signs 6 0x923087a3a371437170313270))).map Grid.toRows)
private def box27686_30_gram461_run0 : Option (Grid 12) := box27686_30_gram461_run0Rows.map Grid.ofRows
private theorem box27686_30_gram461_run0_eq : (box27686_30_gram451_right.bind (run row27686Orientation.signs 6 0x923087a3a371437170313270)) = box27686_30_gram461_run0 := by decide +kernel

private theorem box27686_30_gram461_run : box27686_30_gram451_right.bind (run row27686Orientation.signs 6 0x923087a3a371437170313270) = box27686_30_gram461_run0 :=
  box27686_30_gram461_run0_eq

private def box27686_30_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram461_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram461_left : Option (Grid 12) := box27686_30_gram461_leftRows.map Grid.ofRows
private theorem box27686_30_gram461_left_eq : splitChild? row27686Orientation.signs box27686_30_gram461_run0 0 0 1 10 (108467895340888) false = box27686_30_gram461_left := by decide +kernel

private def box27686_30_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram461_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram461_right : Option (Grid 12) := box27686_30_gram461_rightRows.map Grid.ofRows
private theorem box27686_30_gram461_right_eq : splitChild? row27686Orientation.signs box27686_30_gram461_run0 0 0 1 10 (108467895340888) true = box27686_30_gram461_right := by decide +kernel

private def box27686_30_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram461_left.bind (run row27686Orientation.signs 30 0x91749783917387a19783817387a198408173807387a184a1847184a5817387a185a1817387a1817387a1817387a1a3418573817387a175a154a1a471))).map Grid.toRows)
private def box27686_30_gram462_run0 : Option (Grid 12) := box27686_30_gram462_run0Rows.map Grid.ofRows
private theorem box27686_30_gram462_run0_eq : (box27686_30_gram461_left.bind (run row27686Orientation.signs 30 0x91749783917387a19783817387a198408173807387a184a1847184a5817387a185a1817387a1817387a1817387a1a3418573817387a175a154a1a471)) = box27686_30_gram462_run0 := by decide +kernel

private theorem box27686_30_gram462_run : box27686_30_gram461_left.bind (run row27686Orientation.signs 30 0x91749783917387a19783817387a198408173807387a184a1847184a5817387a185a1817387a1817387a1817387a1a3418573817387a175a154a1a471) = box27686_30_gram462_run0 :=
  box27686_30_gram462_run0_eq

private def box27686_30_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram462_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram462_left : Option (Grid 12) := box27686_30_gram462_leftRows.map Grid.ofRows
private theorem box27686_30_gram462_left_eq : splitChild? row27686Orientation.signs box27686_30_gram462_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram462_left := by decide +kernel

private def box27686_30_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram462_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram462_right : Option (Grid 12) := box27686_30_gram462_rightRows.map Grid.ofRows
private theorem box27686_30_gram462_right_eq : splitChild? row27686Orientation.signs box27686_30_gram462_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram462_right := by decide +kernel

private def box27686_30_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram462_left.bind (run row27686Orientation.signs 20 0x7193978387a18190981091a490a4a194a974a98397839173a073807387a18091a471a37197417031))).map Grid.toRows)
private def box27686_30_gram463_run0 : Option (Grid 12) := box27686_30_gram463_run0Rows.map Grid.ofRows
private theorem box27686_30_gram463_run0_eq : (box27686_30_gram462_left.bind (run row27686Orientation.signs 20 0x7193978387a18190981091a490a4a194a974a98397839173a073807387a18091a471a37197417031)) = box27686_30_gram463_run0 := by decide +kernel

private theorem box27686_30_gram463_run : box27686_30_gram462_left.bind (run row27686Orientation.signs 20 0x7193978387a18190981091a490a4a194a974a98397839173a073807387a18091a471a37197417031) = box27686_30_gram463_run0 :=
  box27686_30_gram463_run0_eq

def box27686_30_gram463 : Tree 12 := .close 20 0x7193978387a18190981091a490a4a194a974a98397839173a073807387a18091a471a37197417031
private theorem box27686_30_gram463_checked : box27686_30_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram462_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram463_run (by decide +kernel)

private def box27686_30_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram462_right.bind (run row27686Orientation.signs 30 0x52b6b573b2735273b753b7813270b398b198b183987387a19731b398b794b184917497839873817387a1537187418493817387a175a1437197317031))).map Grid.toRows)
private def box27686_30_gram464_run0 : Option (Grid 12) := box27686_30_gram464_run0Rows.map Grid.ofRows
private theorem box27686_30_gram464_run0_eq : (box27686_30_gram462_right.bind (run row27686Orientation.signs 30 0x52b6b573b2735273b753b7813270b398b198b183987387a19731b398b794b184917497839873817387a1537187418493817387a175a1437197317031)) = box27686_30_gram464_run0 := by decide +kernel

private theorem box27686_30_gram464_run : box27686_30_gram462_right.bind (run row27686Orientation.signs 30 0x52b6b573b2735273b753b7813270b398b198b183987387a19731b398b794b184917497839873817387a1537187418493817387a175a1437197317031) = box27686_30_gram464_run0 :=
  box27686_30_gram464_run0_eq

def box27686_30_gram464 : Tree 12 := .close 30 0x52b6b573b2735273b753b7813270b398b198b183987387a19731b398b794b184917497839873817387a1537187418493817387a175a1437197317031
private theorem box27686_30_gram464_checked : box27686_30_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram462_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram464_run (by decide +kernel)

def box27686_30_gram462 : Tree 12 := .split 30 0x91749783917387a19783817387a198408173807387a184a1847184a5817387a185a1817387a1817387a1817387a1a3418573817387a175a154a1a471 1 7 (-86013174373093) box27686_30_gram463 box27686_30_gram464
private theorem box27686_30_gram462_checked : box27686_30_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram461_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram462_run box27686_30_gram462_left_eq box27686_30_gram462_right_eq box27686_30_gram463_checked box27686_30_gram464_checked

private def box27686_30_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram461_right.bind (run row27686Orientation.signs 3 0xa34187a1a471))).map Grid.toRows)
private def box27686_30_gram465_run0 : Option (Grid 12) := box27686_30_gram465_run0Rows.map Grid.ofRows
private theorem box27686_30_gram465_run0_eq : (box27686_30_gram461_right.bind (run row27686Orientation.signs 3 0xa34187a1a471)) = box27686_30_gram465_run0 := by decide +kernel

private theorem box27686_30_gram465_run : box27686_30_gram461_right.bind (run row27686Orientation.signs 3 0xa34187a1a471) = box27686_30_gram465_run0 :=
  box27686_30_gram465_run0_eq

private def box27686_30_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram465_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram465_left : Option (Grid 12) := box27686_30_gram465_leftRows.map Grid.ofRows
private theorem box27686_30_gram465_left_eq : splitChild? row27686Orientation.signs box27686_30_gram465_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram465_left := by decide +kernel

private def box27686_30_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram465_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram465_right : Option (Grid 12) := box27686_30_gram465_rightRows.map Grid.ofRows
private theorem box27686_30_gram465_right_eq : splitChild? row27686Orientation.signs box27686_30_gram465_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram465_right := by decide +kernel

private def box27686_30_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram465_left.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a390a3b193a9839783917381738073507387a184a170518741a341a490a940b398a09490a38493a98397838173a0735073a091847170518741a3415041a490a94098409140917487a390a38493a98397838173a0738471547153717051a3415041403184a0a940981087a380a38473a0738073914375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram466_run0 : Option (Grid 12) := box27686_30_gram466_run0Rows.map Grid.ofRows
private theorem box27686_30_gram466_run0_eq : (box27686_30_gram465_left.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a390a3b193a9839783917381738073507387a184a170518741a341a490a940b398a09490a38493a98397838173a0735073a091847170518741a3415041a490a94098409140917487a390a38493a98397838173a0738471547153717051a3415041403184a0a940981087a380a38473a0738073914375a154a1a471a37143717031)) = box27686_30_gram466_run0 := by decide +kernel

private def box27686_30_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram466_run0.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a390a3b193a9839783917381738073507387a184a170518741a341a490a940b398a09490a38493a98397838173a0735073a091847170518741a3415041a490a940))).map Grid.toRows)
private def box27686_30_gram466_run32 : Option (Grid 12) := box27686_30_gram466_run32Rows.map Grid.ofRows
private theorem box27686_30_gram466_run32_eq : (box27686_30_gram466_run0.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a390a3b193a9839783917381738073507387a184a170518741a341a490a940b398a09490a38493a98397838173a0735073a091847170518741a3415041a490a940)) = box27686_30_gram466_run32 := by decide +kernel

private def box27686_30_gram466_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram466_run32.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a3))).map Grid.toRows)
private def box27686_30_gram466_run64 : Option (Grid 12) := box27686_30_gram466_run64Rows.map Grid.ofRows
private theorem box27686_30_gram466_run64_eq : (box27686_30_gram466_run32.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a3)) = box27686_30_gram466_run64 := by decide +kernel

private def box27686_30_gram466_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram466_run64.bind (run row27686Orientation.signs 16 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174))).map Grid.toRows)
private def box27686_30_gram466_run96 : Option (Grid 12) := box27686_30_gram466_run96Rows.map Grid.ofRows
private theorem box27686_30_gram466_run96_eq : (box27686_30_gram466_run64.bind (run row27686Orientation.signs 16 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174)) = box27686_30_gram466_run96 := by decide +kernel

private theorem box27686_30_gram466_run : box27686_30_gram465_left.bind (run row27686Orientation.signs 112 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a390a3b193a9839783917381738073507387a184a170518741a341a490a940b398a09490a38493a98397838173a0735073a091847170518741a3415041a490a94098409140917487a390a38493a98397838173a0738471547153717051a3415041403184a0a940981087a380a38473a0738073914375a154a1a471a37143717031) = box27686_30_gram466_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a390a3b193a9839783917381738073507387a184a170518741a341a490a940b398a09490a38493a98397838173a0735073a091847170518741a3415041a490a94098409140917487a390a38493a98397838173a0738471547153717051a3415041403184a0a940981087a380a38473a0738073914375a154a1a471a37143717031 box27686_30_gram466_run0_eq (run_from_eq row27686Orientation.signs 32 48 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a390a3b193a9839783917381738073507387a184a170518741a341a490a940b398a09490a38493a98397838173a0735073a091847170518741a3415041a490a940 box27686_30_gram466_run32_eq (run_from_eq row27686Orientation.signs 32 16 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a3 box27686_30_gram466_run64_eq (box27686_30_gram466_run96_eq)))

def box27686_30_gram466 : Tree 12 := .close 112 0xb25353b2b562b352b532b281819032709810b398b19852b6b1a5b26570949174b2a390a38193a98397839873b573a2738273527391732173807387a1a0918091ba81b78170518741a3419731a4903270a940b398b198a098b794a094917498a390a3b193a9839783917381738073507387a184a170518741a341a490a940b398a09490a38493a98397838173a0735073a091847170518741a3415041a490a94098409140917487a390a38493a98397838173a0738471547153717051a3415041403184a0a940981087a380a38473a0738073914375a154a1a471a37143717031
private theorem box27686_30_gram466_checked : box27686_30_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram465_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram466_run (by decide +kernel)

private def box27686_30_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram465_right.bind (run row27686Orientation.signs 32 0x817387a184718741817387a18741817387a1817387a18741a94090a3b193817387a18741b39898a381738741a940984091748493a983978381738471981087a3a07380735371a341403184a787a3914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram467_run0 : Option (Grid 12) := box27686_30_gram467_run0Rows.map Grid.ofRows
private theorem box27686_30_gram467_run0_eq : (box27686_30_gram465_right.bind (run row27686Orientation.signs 32 0x817387a184718741817387a18741817387a1817387a18741a94090a3b193817387a18741b39898a381738741a940984091748493a983978381738471981087a3a07380735371a341403184a787a3914387a175a1a471a37143717031)) = box27686_30_gram467_run0 := by decide +kernel

private def box27686_30_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram467_run0.bind (run row27686Orientation.signs 14 0x817387a184718741817387a18741817387a1817387a18741a94090a3))).map Grid.toRows)
private def box27686_30_gram467_run32 : Option (Grid 12) := box27686_30_gram467_run32Rows.map Grid.ofRows
private theorem box27686_30_gram467_run32_eq : (box27686_30_gram467_run0.bind (run row27686Orientation.signs 14 0x817387a184718741817387a18741817387a1817387a18741a94090a3)) = box27686_30_gram467_run32 := by decide +kernel

private theorem box27686_30_gram467_run : box27686_30_gram465_right.bind (run row27686Orientation.signs 46 0x817387a184718741817387a18741817387a1817387a18741a94090a3b193817387a18741b39898a381738741a940984091748493a983978381738471981087a3a07380735371a341403184a787a3914387a175a1a471a37143717031) = box27686_30_gram467_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x817387a184718741817387a18741817387a1817387a18741a94090a3b193817387a18741b39898a381738741a940984091748493a983978381738471981087a3a07380735371a341403184a787a3914387a175a1a471a37143717031 box27686_30_gram467_run0_eq (box27686_30_gram467_run32_eq)

private def box27686_30_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram467_run32 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram467_left : Option (Grid 12) := box27686_30_gram467_leftRows.map Grid.ofRows
private theorem box27686_30_gram467_left_eq : splitChild? row27686Orientation.signs box27686_30_gram467_run32 0 0 3 7 (15942756206754) false = box27686_30_gram467_left := by decide +kernel

private def box27686_30_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram467_run32 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram467_right : Option (Grid 12) := box27686_30_gram467_rightRows.map Grid.ofRows
private theorem box27686_30_gram467_right_eq : splitChild? row27686Orientation.signs box27686_30_gram467_run32 0 0 3 7 (15942756206754) true = box27686_30_gram467_right := by decide +kernel

private def box27686_30_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram467_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b792973192a0b2a8b398b785b265917498a392a39783b5738573a2738273527387a1ba81b781857187413270a940b398b198b794917498a390a3a983978391738173a07387a1a37153717031))).map Grid.toRows)
private def box27686_30_gram468_run0 : Option (Grid 12) := box27686_30_gram468_run0Rows.map Grid.ofRows
private theorem box27686_30_gram468_run0_eq : (box27686_30_gram467_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b792973192a0b2a8b398b785b265917498a392a39783b5738573a2738273527387a1ba81b781857187413270a940b398b198b794917498a390a3a983978391738173a07387a1a37153717031)) = box27686_30_gram468_run0 := by decide +kernel

private def box27686_30_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram468_run0.bind (run row27686Orientation.signs 9 0x52b6b573b273b792973192a0b2a8b398b785))).map Grid.toRows)
private def box27686_30_gram468_run32 : Option (Grid 12) := box27686_30_gram468_run32Rows.map Grid.ofRows
private theorem box27686_30_gram468_run32_eq : (box27686_30_gram468_run0.bind (run row27686Orientation.signs 9 0x52b6b573b273b792973192a0b2a8b398b785)) = box27686_30_gram468_run32 := by decide +kernel

private theorem box27686_30_gram468_run : box27686_30_gram467_left.bind (run row27686Orientation.signs 41 0x52b6b573b273b792973192a0b2a8b398b785b265917498a392a39783b5738573a2738273527387a1ba81b781857187413270a940b398b198b794917498a390a3a983978391738173a07387a1a37153717031) = box27686_30_gram468_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b573b273b792973192a0b2a8b398b785b265917498a392a39783b5738573a2738273527387a1ba81b781857187413270a940b398b198b794917498a390a3a983978391738173a07387a1a37153717031 box27686_30_gram468_run0_eq (box27686_30_gram468_run32_eq)

def box27686_30_gram468 : Tree 12 := .close 41 0x52b6b573b273b792973192a0b2a8b398b785b265917498a392a39783b5738573a2738273527387a1ba81b781857187413270a940b398b198b794917498a390a3a983978391738173a07387a1a37153717031
private theorem box27686_30_gram468_checked : box27686_30_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram468_run (by decide +kernel)

private def box27686_30_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram467_right.bind (run row27686Orientation.signs 32 0xb753b562b732b281b2a8b398b198b265b184917497839873b573a273827352738173217387a1ba81b7818471874197313270b398b198b794917498a387a3849397839173817387a1a371437187417031))).map Grid.toRows)
private def box27686_30_gram469_run0 : Option (Grid 12) := box27686_30_gram469_run0Rows.map Grid.ofRows
private theorem box27686_30_gram469_run0_eq : (box27686_30_gram467_right.bind (run row27686Orientation.signs 32 0xb753b562b732b281b2a8b398b198b265b184917497839873b573a273827352738173217387a1ba81b7818471874197313270b398b198b794917498a387a3849397839173817387a1a371437187417031)) = box27686_30_gram469_run0 := by decide +kernel

private def box27686_30_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram469_run0.bind (run row27686Orientation.signs 8 0xb753b562b732b281b2a8b398b198b265))).map Grid.toRows)
private def box27686_30_gram469_run32 : Option (Grid 12) := box27686_30_gram469_run32Rows.map Grid.ofRows
private theorem box27686_30_gram469_run32_eq : (box27686_30_gram469_run0.bind (run row27686Orientation.signs 8 0xb753b562b732b281b2a8b398b198b265)) = box27686_30_gram469_run32 := by decide +kernel

private theorem box27686_30_gram469_run : box27686_30_gram467_right.bind (run row27686Orientation.signs 40 0xb753b562b732b281b2a8b398b198b265b184917497839873b573a273827352738173217387a1ba81b7818471874197313270b398b198b794917498a387a3849397839173817387a1a371437187417031) = box27686_30_gram469_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb753b562b732b281b2a8b398b198b265b184917497839873b573a273827352738173217387a1ba81b7818471874197313270b398b198b794917498a387a3849397839173817387a1a371437187417031 box27686_30_gram469_run0_eq (box27686_30_gram469_run32_eq)

def box27686_30_gram469 : Tree 12 := .close 40 0xb753b562b732b281b2a8b398b198b265b184917497839873b573a273827352738173217387a1ba81b7818471874197313270b398b198b794917498a387a3849397839173817387a1a371437187417031
private theorem box27686_30_gram469_checked : box27686_30_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram467_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram469_run (by decide +kernel)

def box27686_30_gram467 : Tree 12 := .split 46 0x817387a184718741817387a18741817387a1817387a18741a94090a3b193817387a18741b39898a381738741a940984091748493a983978381738471981087a3a07380735371a341403184a787a3914387a175a1a471a37143717031 3 7 (15942756206754) box27686_30_gram468 box27686_30_gram469
private theorem box27686_30_gram467_checked : box27686_30_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram465_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram467_run box27686_30_gram467_left_eq box27686_30_gram467_right_eq box27686_30_gram468_checked box27686_30_gram469_checked

def box27686_30_gram465 : Tree 12 := .split 3 0xa34187a1a471 1 7 (-86013174373093) box27686_30_gram466 box27686_30_gram467
private theorem box27686_30_gram465_checked : box27686_30_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram461_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram465_run box27686_30_gram465_left_eq box27686_30_gram465_right_eq box27686_30_gram466_checked box27686_30_gram467_checked

def box27686_30_gram461 : Tree 12 := .split 6 0x923087a3a371437170313270 1 10 (108467895340888) box27686_30_gram462 box27686_30_gram465
private theorem box27686_30_gram461_checked : box27686_30_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram451_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram461_run box27686_30_gram461_left_eq box27686_30_gram461_right_eq box27686_30_gram462_checked box27686_30_gram465_checked

def box27686_30_gram451 : Tree 12 := .split 4 0xa94143a7a471a371 3 7 (10076956707081) box27686_30_gram452 box27686_30_gram461
theorem box27686_30_gram451_checked : box27686_30_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram439_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram451_run box27686_30_gram451_left_eq box27686_30_gram451_right_eq box27686_30_gram452_checked box27686_30_gram461_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
