module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram0_right.bind (run row30493Orientation.signs 5 0x21539832b36121303120))).map Grid.toRows)
private def box30493_5_gram122_run0 : Option (Grid 12) := box30493_5_gram122_run0Rows.map Grid.ofRows
private theorem box30493_5_gram122_run0_eq : (box30493_5_gram0_right.bind (run row30493Orientation.signs 5 0x21539832b36121303120)) = box30493_5_gram122_run0 := by decide +kernel

private theorem box30493_5_gram122_run : box30493_5_gram0_right.bind (run row30493Orientation.signs 5 0x21539832b36121303120) = box30493_5_gram122_run0 :=
  box30493_5_gram122_run0_eq

private def box30493_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram122_run0 0 0 3 5 (-81667850810513) false).map Grid.toRows)
private def box30493_5_gram122_left : Option (Grid 12) := box30493_5_gram122_leftRows.map Grid.ofRows
private theorem box30493_5_gram122_left_eq : splitChild? row30493Orientation.signs box30493_5_gram122_run0 0 0 3 5 (-81667850810513) false = box30493_5_gram122_left := by decide +kernel

private def box30493_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram122_run0 0 0 3 5 (-81667850810513) true).map Grid.toRows)
private def box30493_5_gram122_right : Option (Grid 12) := box30493_5_gram122_rightRows.map Grid.ofRows
private theorem box30493_5_gram122_right_eq : splitChild? row30493Orientation.signs box30493_5_gram122_run0 0 0 3 5 (-81667850810513) true = box30493_5_gram122_right := by decide +kernel

private def box30493_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram122_left.bind (run row30493Orientation.signs 32 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b3714371a34174b5b475b1754075b1a4a154547174b5b47554717450712074b5b4757492439275627032503232517631543142314031745031204310549671534392756253626352506132517631423140317421b3607120312064104210b075b0725362635261526052703250323251403153213120326571532153536263529532))).map Grid.toRows)
private def box30493_5_gram123_run0 : Option (Grid 12) := box30493_5_gram123_run0Rows.map Grid.ofRows
private theorem box30493_5_gram123_run0_eq : (box30493_5_gram122_left.bind (run row30493Orientation.signs 32 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b3714371a34174b5b475b1754075b1a4a154547174b5b47554717450712074b5b4757492439275627032503232517631543142314031745031204310549671534392756253626352506132517631423140317421b3607120312064104210b075b0725362635261526052703250323251403153213120326571532153536263529532)) = box30493_5_gram123_run0 := by decide +kernel

private def box30493_5_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram123_run0.bind (run row30493Orientation.signs 32 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b3714371a34174b5b475b1754075b1a4a154547174b5b47554717450712074b5b4757492439275627032503232517631543142314031745031204310549671534392))).map Grid.toRows)
private def box30493_5_gram123_run32 : Option (Grid 12) := box30493_5_gram123_run32Rows.map Grid.ofRows
private theorem box30493_5_gram123_run32_eq : (box30493_5_gram123_run0.bind (run row30493Orientation.signs 32 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b3714371a34174b5b475b1754075b1a4a154547174b5b47554717450712074b5b4757492439275627032503232517631543142314031745031204310549671534392)) = box30493_5_gram123_run32 := by decide +kernel

private def box30493_5_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram123_run32.bind (run row30493Orientation.signs 32 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b371))).map Grid.toRows)
private def box30493_5_gram123_run64 : Option (Grid 12) := box30493_5_gram123_run64Rows.map Grid.ofRows
private theorem box30493_5_gram123_run64_eq : (box30493_5_gram123_run32.bind (run row30493Orientation.signs 32 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b371)) = box30493_5_gram123_run64 := by decide +kernel

private theorem box30493_5_gram123_run : box30493_5_gram122_left.bind (run row30493Orientation.signs 96 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b3714371a34174b5b475b1754075b1a4a154547174b5b47554717450712074b5b4757492439275627032503232517631543142314031745031204310549671534392756253626352506132517631423140317421b3607120312064104210b075b0725362635261526052703250323251403153213120326571532153536263529532) = box30493_5_gram123_run64 :=
  run_from_eq row30493Orientation.signs 32 64 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b3714371a34174b5b475b1754075b1a4a154547174b5b47554717450712074b5b4757492439275627032503232517631543142314031745031204310549671534392756253626352506132517631423140317421b3607120312064104210b075b0725362635261526052703250323251403153213120326571532153536263529532 box30493_5_gram123_run0_eq (run_from_eq row30493Orientation.signs 32 32 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b3714371a34174b5b475b1754075b1a4a154547174b5b47554717450712074b5b4757492439275627032503232517631543142314031745031204310549671534392 box30493_5_gram123_run32_eq (box30493_5_gram123_run64_eq))

def box30493_5_gram123 : Tree 12 := .close 96 0x653263b1b371b160712071b570b5b075b1a4a1b3b16360727562635276b1b371b061a3417631b160b475b075b1a4b054a1b3b06371536072536263525471b3714371a34174b5b475b1754075b1a4a154547174b5b47554717450712074b5b4757492439275627032503232517631543142314031745031204310549671534392756253626352506132517631423140317421b3607120312064104210b075b0725362635261526052703250323251403153213120326571532153536263529532
private theorem box30493_5_gram123_checked : box30493_5_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram122_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram123_run (by decide +kernel)

private def box30493_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram122_right.bind (run row30493Orientation.signs 1 0x3265))).map Grid.toRows)
private def box30493_5_gram124_run0 : Option (Grid 12) := box30493_5_gram124_run0Rows.map Grid.ofRows
private theorem box30493_5_gram124_run0_eq : (box30493_5_gram122_right.bind (run row30493Orientation.signs 1 0x3265)) = box30493_5_gram124_run0 := by decide +kernel

private theorem box30493_5_gram124_run : box30493_5_gram122_right.bind (run row30493Orientation.signs 1 0x3265) = box30493_5_gram124_run0 :=
  box30493_5_gram124_run0_eq

private def box30493_5_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram124_run0 0 0 2 3 (145478338877152) false).map Grid.toRows)
private def box30493_5_gram124_left : Option (Grid 12) := box30493_5_gram124_leftRows.map Grid.ofRows
private theorem box30493_5_gram124_left_eq : splitChild? row30493Orientation.signs box30493_5_gram124_run0 0 0 2 3 (145478338877152) false = box30493_5_gram124_left := by decide +kernel

private def box30493_5_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram124_run0 0 0 2 3 (145478338877152) true).map Grid.toRows)
private def box30493_5_gram124_right : Option (Grid 12) := box30493_5_gram124_rightRows.map Grid.ofRows
private theorem box30493_5_gram124_right_eq : splitChild? row30493Orientation.signs box30493_5_gram124_run0 0 0 2 3 (145478338877152) true = box30493_5_gram124_right := by decide +kernel

private def box30493_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram124_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_5_gram125_run0 : Option (Grid 12) := box30493_5_gram125_run0Rows.map Grid.ofRows
private theorem box30493_5_gram125_run0_eq : (box30493_5_gram124_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_5_gram125_run0 := by decide +kernel

private theorem box30493_5_gram125_run : box30493_5_gram124_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_5_gram125_run0 :=
  box30493_5_gram125_run0_eq

private def box30493_5_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram125_run0 0 0 3 5 (-50325702524100) false).map Grid.toRows)
private def box30493_5_gram125_left : Option (Grid 12) := box30493_5_gram125_leftRows.map Grid.ofRows
private theorem box30493_5_gram125_left_eq : splitChild? row30493Orientation.signs box30493_5_gram125_run0 0 0 3 5 (-50325702524100) false = box30493_5_gram125_left := by decide +kernel

private def box30493_5_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram125_run0 0 0 3 5 (-50325702524100) true).map Grid.toRows)
private def box30493_5_gram125_right : Option (Grid 12) := box30493_5_gram125_rightRows.map Grid.ofRows
private theorem box30493_5_gram125_right_eq : splitChild? row30493Orientation.signs box30493_5_gram125_run0 0 0 3 5 (-50325702524100) true = box30493_5_gram125_right := by decide +kernel

private def box30493_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram125_left.bind (run row30493Orientation.signs 4 0x4031312071532153))).map Grid.toRows)
private def box30493_5_gram126_run0 : Option (Grid 12) := box30493_5_gram126_run0Rows.map Grid.ofRows
private theorem box30493_5_gram126_run0_eq : (box30493_5_gram125_left.bind (run row30493Orientation.signs 4 0x4031312071532153)) = box30493_5_gram126_run0 := by decide +kernel

private theorem box30493_5_gram126_run : box30493_5_gram125_left.bind (run row30493Orientation.signs 4 0x4031312071532153) = box30493_5_gram126_run0 :=
  box30493_5_gram126_run0_eq

private def box30493_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram126_run0 0 0 2 3 (128986182643025) false).map Grid.toRows)
private def box30493_5_gram126_left : Option (Grid 12) := box30493_5_gram126_leftRows.map Grid.ofRows
private theorem box30493_5_gram126_left_eq : splitChild? row30493Orientation.signs box30493_5_gram126_run0 0 0 2 3 (128986182643025) false = box30493_5_gram126_left := by decide +kernel

private def box30493_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram126_run0 0 0 2 3 (128986182643025) true).map Grid.toRows)
private def box30493_5_gram126_right : Option (Grid 12) := box30493_5_gram126_rightRows.map Grid.ofRows
private theorem box30493_5_gram126_right_eq : splitChild? row30493Orientation.signs box30493_5_gram126_run0 0 0 2 3 (128986182643025) true = box30493_5_gram126_right := by decide +kernel

private def box30493_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram126_left.bind (run row30493Orientation.signs 2 0xb0727032))).map Grid.toRows)
private def box30493_5_gram127_run0 : Option (Grid 12) := box30493_5_gram127_run0Rows.map Grid.ofRows
private theorem box30493_5_gram127_run0_eq : (box30493_5_gram126_left.bind (run row30493Orientation.signs 2 0xb0727032)) = box30493_5_gram127_run0 := by decide +kernel

private theorem box30493_5_gram127_run : box30493_5_gram126_left.bind (run row30493Orientation.signs 2 0xb0727032) = box30493_5_gram127_run0 :=
  box30493_5_gram127_run0_eq

private def box30493_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram127_run0 0 0 3 5 (-65996776667307) false).map Grid.toRows)
private def box30493_5_gram127_left : Option (Grid 12) := box30493_5_gram127_leftRows.map Grid.ofRows
private theorem box30493_5_gram127_left_eq : splitChild? row30493Orientation.signs box30493_5_gram127_run0 0 0 3 5 (-65996776667307) false = box30493_5_gram127_left := by decide +kernel

private def box30493_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram127_run0 0 0 3 5 (-65996776667307) true).map Grid.toRows)
private def box30493_5_gram127_right : Option (Grid 12) := box30493_5_gram127_rightRows.map Grid.ofRows
private theorem box30493_5_gram127_right_eq : splitChild? row30493Orientation.signs box30493_5_gram127_run0 0 0 3 5 (-65996776667307) true = box30493_5_gram127_right := by decide +kernel

private def box30493_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram127_left.bind (run row30493Orientation.signs 16 0x763190314310985361539531403171203120b375865374537153215363529532))).map Grid.toRows)
private def box30493_5_gram128_run0 : Option (Grid 12) := box30493_5_gram128_run0Rows.map Grid.ofRows
private theorem box30493_5_gram128_run0_eq : (box30493_5_gram127_left.bind (run row30493Orientation.signs 16 0x763190314310985361539531403171203120b375865374537153215363529532)) = box30493_5_gram128_run0 := by decide +kernel

private theorem box30493_5_gram128_run : box30493_5_gram127_left.bind (run row30493Orientation.signs 16 0x763190314310985361539531403171203120b375865374537153215363529532) = box30493_5_gram128_run0 :=
  box30493_5_gram128_run0_eq

private def box30493_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram128_run0 0 0 2 3 (120740104525961) false).map Grid.toRows)
private def box30493_5_gram128_left : Option (Grid 12) := box30493_5_gram128_leftRows.map Grid.ofRows
private theorem box30493_5_gram128_left_eq : splitChild? row30493Orientation.signs box30493_5_gram128_run0 0 0 2 3 (120740104525961) false = box30493_5_gram128_left := by decide +kernel

private def box30493_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram128_run0 0 0 2 3 (120740104525961) true).map Grid.toRows)
private def box30493_5_gram128_right : Option (Grid 12) := box30493_5_gram128_rightRows.map Grid.ofRows
private theorem box30493_5_gram128_right_eq : splitChild? row30493Orientation.signs box30493_5_gram128_run0 0 0 2 3 (120740104525961) true = box30493_5_gram128_right := by decide +kernel

private def box30493_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram128_left.bind (run row30493Orientation.signs 23 0x817384bab4757450749397839853957154315496b85387535032872071206410b375809350736072753290327032))).map Grid.toRows)
private def box30493_5_gram129_run0 : Option (Grid 12) := box30493_5_gram129_run0Rows.map Grid.ofRows
private theorem box30493_5_gram129_run0_eq : (box30493_5_gram128_left.bind (run row30493Orientation.signs 23 0x817384bab4757450749397839853957154315496b85387535032872071206410b375809350736072753290327032)) = box30493_5_gram129_run0 := by decide +kernel

private theorem box30493_5_gram129_run : box30493_5_gram128_left.bind (run row30493Orientation.signs 23 0x817384bab4757450749397839853957154315496b85387535032872071206410b375809350736072753290327032) = box30493_5_gram129_run0 :=
  box30493_5_gram129_run0_eq

private def box30493_5_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram129_run0 0 0 3 5 (-73832313738910) false).map Grid.toRows)
private def box30493_5_gram129_left : Option (Grid 12) := box30493_5_gram129_leftRows.map Grid.ofRows
private theorem box30493_5_gram129_left_eq : splitChild? row30493Orientation.signs box30493_5_gram129_run0 0 0 3 5 (-73832313738910) false = box30493_5_gram129_left := by decide +kernel

private def box30493_5_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram129_run0 0 0 3 5 (-73832313738910) true).map Grid.toRows)
private def box30493_5_gram129_right : Option (Grid 12) := box30493_5_gram129_rightRows.map Grid.ofRows
private theorem box30493_5_gram129_right_eq : splitChild? row30493Orientation.signs box30493_5_gram129_run0 0 0 3 5 (-73832313738910) true = box30493_5_gram129_right := by decide +kernel

private def box30493_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram129_left.bind (run row30493Orientation.signs 27 0x653263b1b37171b6b1a4a1b3b16361537632b480312084baa3b8b475b375b075b1a4a1848073b8538753745381532153635275325032))).map Grid.toRows)
private def box30493_5_gram130_run0 : Option (Grid 12) := box30493_5_gram130_run0Rows.map Grid.ofRows
private theorem box30493_5_gram130_run0_eq : (box30493_5_gram129_left.bind (run row30493Orientation.signs 27 0x653263b1b37171b6b1a4a1b3b16361537632b480312084baa3b8b475b375b075b1a4a1848073b8538753745381532153635275325032)) = box30493_5_gram130_run0 := by decide +kernel

private theorem box30493_5_gram130_run : box30493_5_gram129_left.bind (run row30493Orientation.signs 27 0x653263b1b37171b6b1a4a1b3b16361537632b480312084baa3b8b475b375b075b1a4a1848073b8538753745381532153635275325032) = box30493_5_gram130_run0 :=
  box30493_5_gram130_run0_eq

def box30493_5_gram130 : Tree 12 := .close 27 0x653263b1b37171b6b1a4a1b3b16361537632b480312084baa3b8b475b375b075b1a4a1848073b8538753745381532153635275325032
private theorem box30493_5_gram130_checked : box30493_5_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram129_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram130_run (by decide +kernel)

private def box30493_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram129_right.bind (run row30493Orientation.signs 30 0x81baa1b771b6b1a4a1b3a783b853b15381536153a3b1b450872071203120a3b840b5b375b075b1a4a184807387537653b15381532153753250325431))).map Grid.toRows)
private def box30493_5_gram131_run0 : Option (Grid 12) := box30493_5_gram131_run0Rows.map Grid.ofRows
private theorem box30493_5_gram131_run0_eq : (box30493_5_gram129_right.bind (run row30493Orientation.signs 30 0x81baa1b771b6b1a4a1b3a783b853b15381536153a3b1b450872071203120a3b840b5b375b075b1a4a184807387537653b15381532153753250325431)) = box30493_5_gram131_run0 := by decide +kernel

private theorem box30493_5_gram131_run : box30493_5_gram129_right.bind (run row30493Orientation.signs 30 0x81baa1b771b6b1a4a1b3a783b853b15381536153a3b1b450872071203120a3b840b5b375b075b1a4a184807387537653b15381532153753250325431) = box30493_5_gram131_run0 :=
  box30493_5_gram131_run0_eq

def box30493_5_gram131 : Tree 12 := .close 30 0x81baa1b771b6b1a4a1b3a783b853b15381536153a3b1b450872071203120a3b840b5b375b075b1a4a184807387537653b15381532153753250325431
private theorem box30493_5_gram131_checked : box30493_5_gram131.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram129_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram131_run (by decide +kernel)

def box30493_5_gram129 : Tree 12 := .split 23 0x817384bab4757450749397839853957154315496b85387535032872071206410b375809350736072753290327032 3 5 (-73832313738910) box30493_5_gram130 box30493_5_gram131
private theorem box30493_5_gram129_checked : box30493_5_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram128_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram129_run box30493_5_gram129_left_eq box30493_5_gram129_right_eq box30493_5_gram130_checked box30493_5_gram131_checked

private def box30493_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram128_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b1635063b853815361538492607275627632b43142314031b4508120312043104210b375b07554938273b163b0638753b1536153215343928762756263529832763295327032503276314231403121303120))).map Grid.toRows)
private def box30493_5_gram132_run0 : Option (Grid 12) := box30493_5_gram132_run0Rows.map Grid.ofRows
private theorem box30493_5_gram132_run0_eq : (box30493_5_gram128_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b1635063b853815361538492607275627632b43142314031b4508120312043104210b375b07554938273b163b0638753b1536153215343928762756263529832763295327032503276314231403121303120)) = box30493_5_gram132_run0 := by decide +kernel

private def box30493_5_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram132_run0.bind (run row30493Orientation.signs 18 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b1635063b853815361538492607275627632))).map Grid.toRows)
private def box30493_5_gram132_run32 : Option (Grid 12) := box30493_5_gram132_run32Rows.map Grid.ofRows
private theorem box30493_5_gram132_run32_eq : (box30493_5_gram132_run0.bind (run row30493Orientation.signs 18 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b1635063b853815361538492607275627632)) = box30493_5_gram132_run32 := by decide +kernel

private theorem box30493_5_gram132_run : box30493_5_gram128_right.bind (run row30493Orientation.signs 50 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b1635063b853815361538492607275627632b43142314031b4508120312043104210b375b07554938273b163b0638753b1536153215343928762756263529832763295327032503276314231403121303120) = box30493_5_gram132_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b1635063b853815361538492607275627632b43142314031b4508120312043104210b375b07554938273b163b0638753b1536153215343928762756263529832763295327032503276314231403121303120 box30493_5_gram132_run0_eq (box30493_5_gram132_run32_eq)

def box30493_5_gram132 : Tree 12 := .close 50 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b1635063b853815361538492607275627632b43142314031b4508120312043104210b375b07554938273b163b0638753b1536153215343928762756263529832763295327032503276314231403121303120
private theorem box30493_5_gram132_checked : box30493_5_gram132.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram128_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram132_run (by decide +kernel)

def box30493_5_gram128 : Tree 12 := .split 16 0x763190314310985361539531403171203120b375865374537153215363529532 2 3 (120740104525961) box30493_5_gram129 box30493_5_gram132
private theorem box30493_5_gram128_checked : box30493_5_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram127_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram128_run box30493_5_gram128_left_eq box30493_5_gram128_right_eq box30493_5_gram129_checked box30493_5_gram132_checked

private def box30493_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram127_right.bind (run row30493Orientation.signs 11 0x81538160b853849260524210b3755073865363527532))).map Grid.toRows)
private def box30493_5_gram133_run0 : Option (Grid 12) := box30493_5_gram133_run0Rows.map Grid.ofRows
private theorem box30493_5_gram133_run0_eq : (box30493_5_gram127_right.bind (run row30493Orientation.signs 11 0x81538160b853849260524210b3755073865363527532)) = box30493_5_gram133_run0 := by decide +kernel

private theorem box30493_5_gram133_run : box30493_5_gram127_right.bind (run row30493Orientation.signs 11 0x81538160b853849260524210b3755073865363527532) = box30493_5_gram133_run0 :=
  box30493_5_gram133_run0_eq

private def box30493_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram133_run0 0 0 2 3 (120740104525961) false).map Grid.toRows)
private def box30493_5_gram133_left : Option (Grid 12) := box30493_5_gram133_leftRows.map Grid.ofRows
private theorem box30493_5_gram133_left_eq : splitChild? row30493Orientation.signs box30493_5_gram133_run0 0 0 2 3 (120740104525961) false = box30493_5_gram133_left := by decide +kernel

private def box30493_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram133_run0 0 0 2 3 (120740104525961) true).map Grid.toRows)
private def box30493_5_gram133_right : Option (Grid 12) := box30493_5_gram133_rightRows.map Grid.ofRows
private theorem box30493_5_gram133_right_eq : splitChild? row30493Orientation.signs box30493_5_gram133_run0 0 0 2 3 (120740104525961) true = box30493_5_gram133_right := by decide +kernel

private def box30493_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram133_left.bind (run row30493Orientation.signs 32 0x10b66175b075b1a460727562605276b150b1b0617631b41071b5b1a4a1b3b4534382543143104210a185a5b38253b1535481405181207120a3b8b375b075826550738653615321536352753270325032))).map Grid.toRows)
private def box30493_5_gram134_run0 : Option (Grid 12) := box30493_5_gram134_run0Rows.map Grid.ofRows
private theorem box30493_5_gram134_run0_eq : (box30493_5_gram133_left.bind (run row30493Orientation.signs 32 0x10b66175b075b1a460727562605276b150b1b0617631b41071b5b1a4a1b3b4534382543143104210a185a5b38253b1535481405181207120a3b8b375b075826550738653615321536352753270325032)) = box30493_5_gram134_run0 := by decide +kernel

private def box30493_5_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram134_run0.bind (run row30493Orientation.signs 8 0x10b66175b075b1a460727562605276b1))).map Grid.toRows)
private def box30493_5_gram134_run32 : Option (Grid 12) := box30493_5_gram134_run32Rows.map Grid.ofRows
private theorem box30493_5_gram134_run32_eq : (box30493_5_gram134_run0.bind (run row30493Orientation.signs 8 0x10b66175b075b1a460727562605276b1)) = box30493_5_gram134_run32 := by decide +kernel

private theorem box30493_5_gram134_run : box30493_5_gram133_left.bind (run row30493Orientation.signs 40 0x10b66175b075b1a460727562605276b150b1b0617631b41071b5b1a4a1b3b4534382543143104210a185a5b38253b1535481405181207120a3b8b375b075826550738653615321536352753270325032) = box30493_5_gram134_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x10b66175b075b1a460727562605276b150b1b0617631b41071b5b1a4a1b3b4534382543143104210a185a5b38253b1535481405181207120a3b8b375b075826550738653615321536352753270325032 box30493_5_gram134_run0_eq (box30493_5_gram134_run32_eq)

def box30493_5_gram134 : Tree 12 := .close 40 0x10b66175b075b1a460727562605276b150b1b0617631b41071b5b1a4a1b3b4534382543143104210a185a5b38253b1535481405181207120a3b8b375b075826550738653615321536352753270325032
private theorem box30493_5_gram134_checked : box30493_5_gram134.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram133_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram134_run (by decide +kernel)

private def box30493_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram133_right.bind (run row30493Orientation.signs 32 0x731071b631b6b1a4a1b37653b410b1a4b43171204310b496a185a5b3b953b1538153615321539531403131206410a3b8b375b07561532153635260529532753270325032))).map Grid.toRows)
private def box30493_5_gram135_run0 : Option (Grid 12) := box30493_5_gram135_run0Rows.map Grid.ofRows
private theorem box30493_5_gram135_run0_eq : (box30493_5_gram133_right.bind (run row30493Orientation.signs 32 0x731071b631b6b1a4a1b37653b410b1a4b43171204310b496a185a5b3b953b1538153615321539531403131206410a3b8b375b07561532153635260529532753270325032)) = box30493_5_gram135_run0 := by decide +kernel

private def box30493_5_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram135_run0.bind (run row30493Orientation.signs 2 0x731071b6))).map Grid.toRows)
private def box30493_5_gram135_run32 : Option (Grid 12) := box30493_5_gram135_run32Rows.map Grid.ofRows
private theorem box30493_5_gram135_run32_eq : (box30493_5_gram135_run0.bind (run row30493Orientation.signs 2 0x731071b6)) = box30493_5_gram135_run32 := by decide +kernel

private theorem box30493_5_gram135_run : box30493_5_gram133_right.bind (run row30493Orientation.signs 34 0x731071b631b6b1a4a1b37653b410b1a4b43171204310b496a185a5b3b953b1538153615321539531403131206410a3b8b375b07561532153635260529532753270325032) = box30493_5_gram135_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x731071b631b6b1a4a1b37653b410b1a4b43171204310b496a185a5b3b953b1538153615321539531403131206410a3b8b375b07561532153635260529532753270325032 box30493_5_gram135_run0_eq (box30493_5_gram135_run32_eq)

def box30493_5_gram135 : Tree 12 := .close 34 0x731071b631b6b1a4a1b37653b410b1a4b43171204310b496a185a5b3b953b1538153615321539531403131206410a3b8b375b07561532153635260529532753270325032
private theorem box30493_5_gram135_checked : box30493_5_gram135.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram133_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram135_run (by decide +kernel)

def box30493_5_gram133 : Tree 12 := .split 11 0x81538160b853849260524210b3755073865363527532 2 3 (120740104525961) box30493_5_gram134 box30493_5_gram135
private theorem box30493_5_gram133_checked : box30493_5_gram133.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram127_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram133_run box30493_5_gram133_left_eq box30493_5_gram133_right_eq box30493_5_gram134_checked box30493_5_gram135_checked

def box30493_5_gram127 : Tree 12 := .split 2 0xb0727032 3 5 (-65996776667307) box30493_5_gram128 box30493_5_gram133
private theorem box30493_5_gram127_checked : box30493_5_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram126_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram127_run box30493_5_gram127_left_eq box30493_5_gram127_right_eq box30493_5_gram128_checked box30493_5_gram133_checked

private def box30493_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram126_right.bind (run row30493Orientation.signs 32 0x625161702170213031b671b5b375b1a4a1b3b1636072756276b1b371b361a3417631b41043b571b5b375b075b1a4a184b163b45384927562506176315431423143104210b37581536153549243927562763142314031712031204210b07350738163b063865361532153635298329532703221303120))).map Grid.toRows)
private def box30493_5_gram136_run0 : Option (Grid 12) := box30493_5_gram136_run0Rows.map Grid.ofRows
private theorem box30493_5_gram136_run0_eq : (box30493_5_gram126_right.bind (run row30493Orientation.signs 32 0x625161702170213031b671b5b375b1a4a1b3b1636072756276b1b371b361a3417631b41043b571b5b375b075b1a4a184b163b45384927562506176315431423143104210b37581536153549243927562763142314031712031204210b07350738163b063865361532153635298329532703221303120)) = box30493_5_gram136_run0 := by decide +kernel

private def box30493_5_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram136_run0.bind (run row30493Orientation.signs 27 0x625161702170213031b671b5b375b1a4a1b3b1636072756276b1b371b361a3417631b41043b571b5b375b075b1a4a184b163b4538492))).map Grid.toRows)
private def box30493_5_gram136_run32 : Option (Grid 12) := box30493_5_gram136_run32Rows.map Grid.ofRows
private theorem box30493_5_gram136_run32_eq : (box30493_5_gram136_run0.bind (run row30493Orientation.signs 27 0x625161702170213031b671b5b375b1a4a1b3b1636072756276b1b371b361a3417631b41043b571b5b375b075b1a4a184b163b4538492)) = box30493_5_gram136_run32 := by decide +kernel

private theorem box30493_5_gram136_run : box30493_5_gram126_right.bind (run row30493Orientation.signs 59 0x625161702170213031b671b5b375b1a4a1b3b1636072756276b1b371b361a3417631b41043b571b5b375b075b1a4a184b163b45384927562506176315431423143104210b37581536153549243927562763142314031712031204210b07350738163b063865361532153635298329532703221303120) = box30493_5_gram136_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0x625161702170213031b671b5b375b1a4a1b3b1636072756276b1b371b361a3417631b41043b571b5b375b075b1a4a184b163b45384927562506176315431423143104210b37581536153549243927562763142314031712031204210b07350738163b063865361532153635298329532703221303120 box30493_5_gram136_run0_eq (box30493_5_gram136_run32_eq)

def box30493_5_gram136 : Tree 12 := .close 59 0x625161702170213031b671b5b375b1a4a1b3b1636072756276b1b371b361a3417631b41043b571b5b375b075b1a4a184b163b45384927562506176315431423143104210b37581536153549243927562763142314031712031204210b07350738163b063865361532153635298329532703221303120
private theorem box30493_5_gram136_checked : box30493_5_gram136.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram126_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram136_run (by decide +kernel)

def box30493_5_gram126 : Tree 12 := .split 4 0x4031312071532153 2 3 (128986182643025) box30493_5_gram127 box30493_5_gram136
private theorem box30493_5_gram126_checked : box30493_5_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram125_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram126_run box30493_5_gram126_left_eq box30493_5_gram126_right_eq box30493_5_gram127_checked box30493_5_gram136_checked

private def box30493_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram125_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
private def box30493_5_gram137_run0 : Option (Grid 12) := box30493_5_gram137_run0Rows.map Grid.ofRows
private theorem box30493_5_gram137_run0_eq : (box30493_5_gram125_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_5_gram137_run0 := by decide +kernel

private theorem box30493_5_gram137_run : box30493_5_gram125_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_5_gram137_run0 :=
  box30493_5_gram137_run0_eq

private def box30493_5_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram137_run0 0 0 2 3 (128986182643025) false).map Grid.toRows)
private def box30493_5_gram137_left : Option (Grid 12) := box30493_5_gram137_leftRows.map Grid.ofRows
private theorem box30493_5_gram137_left_eq : splitChild? row30493Orientation.signs box30493_5_gram137_run0 0 0 2 3 (128986182643025) false = box30493_5_gram137_left := by decide +kernel

private def box30493_5_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram137_run0 0 0 2 3 (128986182643025) true).map Grid.toRows)
private def box30493_5_gram137_right : Option (Grid 12) := box30493_5_gram137_rightRows.map Grid.ofRows
private theorem box30493_5_gram137_right_eq : splitChild? row30493Orientation.signs box30493_5_gram137_run0 0 0 2 3 (128986182643025) true = box30493_5_gram137_right := by decide +kernel

private def box30493_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram137_left.bind (run row30493Orientation.signs 7 0x403131204051b375507370325032))).map Grid.toRows)
private def box30493_5_gram138_run0 : Option (Grid 12) := box30493_5_gram138_run0Rows.map Grid.ofRows
private theorem box30493_5_gram138_run0_eq : (box30493_5_gram137_left.bind (run row30493Orientation.signs 7 0x403131204051b375507370325032)) = box30493_5_gram138_run0 := by decide +kernel

private theorem box30493_5_gram138_run : box30493_5_gram137_left.bind (run row30493Orientation.signs 7 0x403131204051b375507370325032) = box30493_5_gram138_run0 :=
  box30493_5_gram138_run0_eq

private def box30493_5_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram138_run0 0 0 3 5 (-34654628380893) false).map Grid.toRows)
private def box30493_5_gram138_left : Option (Grid 12) := box30493_5_gram138_leftRows.map Grid.ofRows
private theorem box30493_5_gram138_left_eq : splitChild? row30493Orientation.signs box30493_5_gram138_run0 0 0 3 5 (-34654628380893) false = box30493_5_gram138_left := by decide +kernel

private def box30493_5_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram138_run0 0 0 3 5 (-34654628380893) true).map Grid.toRows)
private def box30493_5_gram138_right : Option (Grid 12) := box30493_5_gram138_rightRows.map Grid.ofRows
private theorem box30493_5_gram138_right_eq : splitChild? row30493Orientation.signs box30493_5_gram138_run0 0 0 3 5 (-34654628380893) true = box30493_5_gram138_right := by decide +kernel

private def box30493_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram138_left.bind (run row30493Orientation.signs 15 0x84924210a7b387b3215340313120b3758265b85386534253215363527532))).map Grid.toRows)
private def box30493_5_gram139_run0 : Option (Grid 12) := box30493_5_gram139_run0Rows.map Grid.ofRows
private theorem box30493_5_gram139_run0_eq : (box30493_5_gram138_left.bind (run row30493Orientation.signs 15 0x84924210a7b387b3215340313120b3758265b85386534253215363527532)) = box30493_5_gram139_run0 := by decide +kernel

private theorem box30493_5_gram139_run : box30493_5_gram138_left.bind (run row30493Orientation.signs 15 0x84924210a7b387b3215340313120b3758265b85386534253215363527532) = box30493_5_gram139_run0 :=
  box30493_5_gram139_run0_eq

private def box30493_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram139_run0 0 0 2 3 (120740104525961) false).map Grid.toRows)
private def box30493_5_gram139_left : Option (Grid 12) := box30493_5_gram139_leftRows.map Grid.ofRows
private theorem box30493_5_gram139_left_eq : splitChild? row30493Orientation.signs box30493_5_gram139_run0 0 0 2 3 (120740104525961) false = box30493_5_gram139_left := by decide +kernel

private def box30493_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram139_run0 0 0 2 3 (120740104525961) true).map Grid.toRows)
private def box30493_5_gram139_right : Option (Grid 12) := box30493_5_gram139_rightRows.map Grid.ofRows
private theorem box30493_5_gram139_right_eq : splitChild? row30493Orientation.signs box30493_5_gram139_run0 0 0 2 3 (120740104525961) true = box30493_5_gram139_right := by decide +kernel

private def box30493_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram139_left.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b15343825431438031204210a3b840b8a1768073b8537153615321538492b07276324051a680b480316021608720712031205410421092b6b975b375b075a083b273807350739563875386537653b253825361532153b072635260528732753270325032))).map Grid.toRows)
private def box30493_5_gram140_run0 : Option (Grid 12) := box30493_5_gram140_run0Rows.map Grid.ofRows
private theorem box30493_5_gram140_run0_eq : (box30493_5_gram139_left.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b15343825431438031204210a3b840b8a1768073b8537153615321538492b07276324051a680b480316021608720712031205410421092b6b975b375b075a083b273807350739563875386537653b253825361532153b072635260528732753270325032)) = box30493_5_gram140_run0 := by decide +kernel

private def box30493_5_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram140_run0.bind (run row30493Orientation.signs 21 0xb1a4a1b3b453b15343825431438031204210a3b840b8a1768073b8537153615321538492b07276324051))).map Grid.toRows)
private def box30493_5_gram140_run32 : Option (Grid 12) := box30493_5_gram140_run32Rows.map Grid.ofRows
private theorem box30493_5_gram140_run32_eq : (box30493_5_gram140_run0.bind (run row30493Orientation.signs 21 0xb1a4a1b3b453b15343825431438031204210a3b840b8a1768073b8537153615321538492b07276324051)) = box30493_5_gram140_run32 := by decide +kernel

private theorem box30493_5_gram140_run : box30493_5_gram139_left.bind (run row30493Orientation.signs 53 0xb1a4a1b3b453b15343825431438031204210a3b840b8a1768073b8537153615321538492b07276324051a680b480316021608720712031205410421092b6b975b375b075a083b273807350739563875386537653b253825361532153b072635260528732753270325032) = box30493_5_gram140_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0xb1a4a1b3b453b15343825431438031204210a3b840b8a1768073b8537153615321538492b07276324051a680b480316021608720712031205410421092b6b975b375b075a083b273807350739563875386537653b253825361532153b072635260528732753270325032 box30493_5_gram140_run0_eq (box30493_5_gram140_run32_eq)

def box30493_5_gram140 : Tree 12 := .close 53 0xb1a4a1b3b453b15343825431438031204210a3b840b8a1768073b8537153615321538492b07276324051a680b480316021608720712031205410421092b6b975b375b075a083b273807350739563875386537653b253825361532153b072635260528732753270325032
private theorem box30493_5_gram140_checked : box30493_5_gram140.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram139_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram140_run (by decide +kernel)

private def box30493_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram139_right.bind (run row30493Orientation.signs 32 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b8539853b453b153815371538492a98243825431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120))).map Grid.toRows)
private def box30493_5_gram141_run0 : Option (Grid 12) := box30493_5_gram141_run0Rows.map Grid.ofRows
private theorem box30493_5_gram141_run0_eq : (box30493_5_gram139_right.bind (run row30493Orientation.signs 32 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b8539853b453b153815371538492a98243825431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120)) = box30493_5_gram141_run0 := by decide +kernel

private def box30493_5_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram141_run0.bind (run row30493Orientation.signs 32 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b8539853b453b153815371538492a98243825431872081207120312054104210))).map Grid.toRows)
private def box30493_5_gram141_run32 : Option (Grid 12) := box30493_5_gram141_run32Rows.map Grid.ofRows
private theorem box30493_5_gram141_run32_eq : (box30493_5_gram141_run0.bind (run row30493Orientation.signs 32 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b8539853b453b153815371538492a98243825431872081207120312054104210)) = box30493_5_gram141_run32 := by decide +kernel

private def box30493_5_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram141_run32.bind (run row30493Orientation.signs 3 0xb1a4b453b153))).map Grid.toRows)
private def box30493_5_gram141_run64 : Option (Grid 12) := box30493_5_gram141_run64Rows.map Grid.ofRows
private theorem box30493_5_gram141_run64_eq : (box30493_5_gram141_run32.bind (run row30493Orientation.signs 3 0xb1a4b453b153)) = box30493_5_gram141_run64 := by decide +kernel

private theorem box30493_5_gram141_run : box30493_5_gram139_right.bind (run row30493Orientation.signs 67 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b8539853b453b153815371538492a98243825431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120) = box30493_5_gram141_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b8539853b453b153815371538492a98243825431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120 box30493_5_gram141_run0_eq (run_from_eq row30493Orientation.signs 32 3 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b8539853b453b153815371538492a98243825431872081207120312054104210 box30493_5_gram141_run32_eq (box30493_5_gram141_run64_eq))

def box30493_5_gram141 : Tree 12 := .close 67 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b8539853b453b153815371538492a98243825431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120
private theorem box30493_5_gram141_checked : box30493_5_gram141.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram139_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram141_run (by decide +kernel)

def box30493_5_gram139 : Tree 12 := .split 15 0x84924210a7b387b3215340313120b3758265b85386534253215363527532 2 3 (120740104525961) box30493_5_gram140 box30493_5_gram141
private theorem box30493_5_gram139_checked : box30493_5_gram139.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram138_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram139_run box30493_5_gram139_left_eq box30493_5_gram139_right_eq box30493_5_gram140_checked box30493_5_gram141_checked

private def box30493_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram138_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b1534382543131205410421040b8a1768265a7b36153215384924382b07286b0a680b4802160712031204210a3b840b892b680b3b983b273b073a073b85371538492b07260524051216031204210a3b8b3755073b85386537653b253425321536352605275325032))).map Grid.toRows)
private def box30493_5_gram142_run0 : Option (Grid 12) := box30493_5_gram142_run0Rows.map Grid.ofRows
private theorem box30493_5_gram142_run0_eq : (box30493_5_gram138_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b1534382543131205410421040b8a1768265a7b36153215384924382b07286b0a680b4802160712031204210a3b840b892b680b3b983b273b073a073b85371538492b07260524051216031204210a3b8b3755073b85386537653b253425321536352605275325032)) = box30493_5_gram142_run0 := by decide +kernel

private def box30493_5_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram142_run0.bind (run row30493Orientation.signs 23 0xb1a4a1b3b453b1534382543131205410421040b8a1768265a7b36153215384924382b07286b0a680b48021607120))).map Grid.toRows)
private def box30493_5_gram142_run32 : Option (Grid 12) := box30493_5_gram142_run32Rows.map Grid.ofRows
private theorem box30493_5_gram142_run32_eq : (box30493_5_gram142_run0.bind (run row30493Orientation.signs 23 0xb1a4a1b3b453b1534382543131205410421040b8a1768265a7b36153215384924382b07286b0a680b48021607120)) = box30493_5_gram142_run32 := by decide +kernel

private theorem box30493_5_gram142_run : box30493_5_gram138_right.bind (run row30493Orientation.signs 55 0xb1a4a1b3b453b1534382543131205410421040b8a1768265a7b36153215384924382b07286b0a680b4802160712031204210a3b840b892b680b3b983b273b073a073b85371538492b07260524051216031204210a3b8b3755073b85386537653b253425321536352605275325032) = box30493_5_gram142_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0xb1a4a1b3b453b1534382543131205410421040b8a1768265a7b36153215384924382b07286b0a680b4802160712031204210a3b840b892b680b3b983b273b073a073b85371538492b07260524051216031204210a3b8b3755073b85386537653b253425321536352605275325032 box30493_5_gram142_run0_eq (box30493_5_gram142_run32_eq)

def box30493_5_gram142 : Tree 12 := .close 55 0xb1a4a1b3b453b1534382543131205410421040b8a1768265a7b36153215384924382b07286b0a680b4802160712031204210a3b840b892b680b3b983b273b073a073b85371538492b07260524051216031204210a3b8b3755073b85386537653b253425321536352605275325032
private theorem box30493_5_gram142_checked : box30493_5_gram142.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram138_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram142_run (by decide +kernel)

def box30493_5_gram138 : Tree 12 := .split 7 0x403131204051b375507370325032 3 5 (-34654628380893) box30493_5_gram139 box30493_5_gram142
private theorem box30493_5_gram138_checked : box30493_5_gram138.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram137_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram138_run box30493_5_gram138_left_eq box30493_5_gram138_right_eq box30493_5_gram139_checked box30493_5_gram142_checked

private def box30493_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram137_right.bind (run row30493Orientation.signs 7 0x4031312050732153983270322130))).map Grid.toRows)
private def box30493_5_gram143_run0 : Option (Grid 12) := box30493_5_gram143_run0Rows.map Grid.ofRows
private theorem box30493_5_gram143_run0_eq : (box30493_5_gram137_right.bind (run row30493Orientation.signs 7 0x4031312050732153983270322130)) = box30493_5_gram143_run0 := by decide +kernel

private theorem box30493_5_gram143_run : box30493_5_gram137_right.bind (run row30493Orientation.signs 7 0x4031312050732153983270322130) = box30493_5_gram143_run0 :=
  box30493_5_gram143_run0_eq

private def box30493_5_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram143_run0 0 0 3 5 (-34654628380893) false).map Grid.toRows)
private def box30493_5_gram143_left : Option (Grid 12) := box30493_5_gram143_leftRows.map Grid.ofRows
private theorem box30493_5_gram143_left_eq : splitChild? row30493Orientation.signs box30493_5_gram143_run0 0 0 3 5 (-34654628380893) false = box30493_5_gram143_left := by decide +kernel

private def box30493_5_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram143_run0 0 0 3 5 (-34654628380893) true).map Grid.toRows)
private def box30493_5_gram143_right : Option (Grid 12) := box30493_5_gram143_rightRows.map Grid.ofRows
private theorem box30493_5_gram143_right_eq : splitChild? row30493Orientation.signs box30493_5_gram143_run0 0 0 3 5 (-34654628380893) true = box30493_5_gram143_right := by decide +kernel

private def box30493_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram143_left.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b1534382a3415431421043b5b375b1a4a184b453849275625431403143b5b375765342534382756276315431541042108163715361532153438240317120312042108265507386537653215363525032))).map Grid.toRows)
private def box30493_5_gram144_run0 : Option (Grid 12) := box30493_5_gram144_run0Rows.map Grid.ofRows
private theorem box30493_5_gram144_run0_eq : (box30493_5_gram143_left.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b1534382a3415431421043b5b375b1a4a184b453849275625431403143b5b375765342534382756276315431541042108163715361532153438240317120312042108265507386537653215363525032)) = box30493_5_gram144_run0 := by decide +kernel

private def box30493_5_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram144_run0.bind (run row30493Orientation.signs 11 0xb1a4a1b3b453b1534382a3415431421043b5b375b1a4))).map Grid.toRows)
private def box30493_5_gram144_run32 : Option (Grid 12) := box30493_5_gram144_run32Rows.map Grid.ofRows
private theorem box30493_5_gram144_run32_eq : (box30493_5_gram144_run0.bind (run row30493Orientation.signs 11 0xb1a4a1b3b453b1534382a3415431421043b5b375b1a4)) = box30493_5_gram144_run32 := by decide +kernel

private theorem box30493_5_gram144_run : box30493_5_gram143_left.bind (run row30493Orientation.signs 43 0xb1a4a1b3b453b1534382a3415431421043b5b375b1a4a184b453849275625431403143b5b375765342534382756276315431541042108163715361532153438240317120312042108265507386537653215363525032) = box30493_5_gram144_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xb1a4a1b3b453b1534382a3415431421043b5b375b1a4a184b453849275625431403143b5b375765342534382756276315431541042108163715361532153438240317120312042108265507386537653215363525032 box30493_5_gram144_run0_eq (box30493_5_gram144_run32_eq)

def box30493_5_gram144 : Tree 12 := .close 43 0xb1a4a1b3b453b1534382a3415431421043b5b375b1a4a184b453849275625431403143b5b375765342534382756276315431541042108163715361532153438240317120312042108265507386537653215363525032
private theorem box30493_5_gram144_checked : box30493_5_gram144.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram143_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram144_run (by decide +kernel)

private def box30493_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram143_right.bind (run row30493Orientation.signs 18 0xb1a4a1b3a34143b5b1a4a154a583b4535431b153438254104210a3b7b375215375325032))).map Grid.toRows)
private def box30493_5_gram145_run0 : Option (Grid 12) := box30493_5_gram145_run0Rows.map Grid.ofRows
private theorem box30493_5_gram145_run0_eq : (box30493_5_gram143_right.bind (run row30493Orientation.signs 18 0xb1a4a1b3a34143b5b1a4a154a583b4535431b153438254104210a3b7b375215375325032)) = box30493_5_gram145_run0 := by decide +kernel

private theorem box30493_5_gram145_run : box30493_5_gram143_right.bind (run row30493Orientation.signs 18 0xb1a4a1b3a34143b5b1a4a154a583b4535431b153438254104210a3b7b375215375325032) = box30493_5_gram145_run0 :=
  box30493_5_gram145_run0_eq

def box30493_5_gram145 : Tree 12 := .close 18 0xb1a4a1b3a34143b5b1a4a154a583b4535431b153438254104210a3b7b375215375325032
private theorem box30493_5_gram145_checked : box30493_5_gram145.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram143_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram145_run (by decide +kernel)

def box30493_5_gram143 : Tree 12 := .split 7 0x4031312050732153983270322130 3 5 (-34654628380893) box30493_5_gram144 box30493_5_gram145
private theorem box30493_5_gram143_checked : box30493_5_gram143.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram137_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram143_run box30493_5_gram143_left_eq box30493_5_gram143_right_eq box30493_5_gram144_checked box30493_5_gram145_checked

def box30493_5_gram137 : Tree 12 := .split 1 0x5073 2 3 (128986182643025) box30493_5_gram138 box30493_5_gram143
private theorem box30493_5_gram137_checked : box30493_5_gram137.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram125_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram137_run box30493_5_gram137_left_eq box30493_5_gram137_right_eq box30493_5_gram138_checked box30493_5_gram143_checked

def box30493_5_gram125 : Tree 12 := .split 1 0x7032 3 5 (-50325702524100) box30493_5_gram126 box30493_5_gram137
private theorem box30493_5_gram125_checked : box30493_5_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram124_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram125_run box30493_5_gram125_left_eq box30493_5_gram125_right_eq box30493_5_gram126_checked box30493_5_gram137_checked

private def box30493_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram124_right.bind (run row30493Orientation.signs 32 0x32b7b361b261b251b531b1a4a1b3b431b1a4b453b153438254314210a197b375a984a18454937153849243826352615291324031712031204210a3982153983295327032403121303120))).map Grid.toRows)
private def box30493_5_gram146_run0 : Option (Grid 12) := box30493_5_gram146_run0Rows.map Grid.ofRows
private theorem box30493_5_gram146_run0_eq : (box30493_5_gram124_right.bind (run row30493Orientation.signs 32 0x32b7b361b261b251b531b1a4a1b3b431b1a4b453b153438254314210a197b375a984a18454937153849243826352615291324031712031204210a3982153983295327032403121303120)) = box30493_5_gram146_run0 := by decide +kernel

private def box30493_5_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram146_run0.bind (run row30493Orientation.signs 5 0x32b7b361b261b251b531))).map Grid.toRows)
private def box30493_5_gram146_run32 : Option (Grid 12) := box30493_5_gram146_run32Rows.map Grid.ofRows
private theorem box30493_5_gram146_run32_eq : (box30493_5_gram146_run0.bind (run row30493Orientation.signs 5 0x32b7b361b261b251b531)) = box30493_5_gram146_run32 := by decide +kernel

private theorem box30493_5_gram146_run : box30493_5_gram124_right.bind (run row30493Orientation.signs 37 0x32b7b361b261b251b531b1a4a1b3b431b1a4b453b153438254314210a197b375a984a18454937153849243826352615291324031712031204210a3982153983295327032403121303120) = box30493_5_gram146_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x32b7b361b261b251b531b1a4a1b3b431b1a4b453b153438254314210a197b375a984a18454937153849243826352615291324031712031204210a3982153983295327032403121303120 box30493_5_gram146_run0_eq (box30493_5_gram146_run32_eq)

def box30493_5_gram146 : Tree 12 := .close 37 0x32b7b361b261b251b531b1a4a1b3b431b1a4b453b153438254314210a197b375a984a18454937153849243826352615291324031712031204210a3982153983295327032403121303120
private theorem box30493_5_gram146_checked : box30493_5_gram146.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram124_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram146_run (by decide +kernel)

def box30493_5_gram124 : Tree 12 := .split 1 0x3265 2 3 (145478338877152) box30493_5_gram125 box30493_5_gram146
private theorem box30493_5_gram124_checked : box30493_5_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram122_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram124_run box30493_5_gram124_left_eq box30493_5_gram124_right_eq box30493_5_gram125_checked box30493_5_gram146_checked

def box30493_5_gram122 : Tree 12 := .split 5 0x21539832b36121303120 3 5 (-81667850810513) box30493_5_gram123 box30493_5_gram124
theorem box30493_5_gram122_checked : box30493_5_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram122_run box30493_5_gram122_left_eq box30493_5_gram122_right_eq box30493_5_gram123_checked box30493_5_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
