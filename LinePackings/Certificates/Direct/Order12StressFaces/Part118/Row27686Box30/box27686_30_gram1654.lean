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
private def box27686_30_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1642_right.bind (run row27686Orientation.signs 4 0x97839830807387a1))).map Grid.toRows)
private def box27686_30_gram1654_run0 : Option (Grid 12) := box27686_30_gram1654_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1654_run0_eq : (box27686_30_gram1642_right.bind (run row27686Orientation.signs 4 0x97839830807387a1)) = box27686_30_gram1654_run0 := by decide +kernel

private theorem box27686_30_gram1654_run : box27686_30_gram1642_right.bind (run row27686Orientation.signs 4 0x97839830807387a1) = box27686_30_gram1654_run0 :=
  box27686_30_gram1654_run0_eq

private def box27686_30_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1654_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1654_left : Option (Grid 12) := box27686_30_gram1654_leftRows.map Grid.ofRows
private theorem box27686_30_gram1654_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1654_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1654_left := by decide +kernel

private def box27686_30_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1654_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1654_right : Option (Grid 12) := box27686_30_gram1654_rightRows.map Grid.ofRows
private theorem box27686_30_gram1654_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1654_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1654_right := by decide +kernel

private def box27686_30_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1654_left.bind (run row27686Orientation.signs 32 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198b197917481939783b1839183817387a1b781a08140818471a941973190318490b1809840b398b098b0849174b1938193b78397839183b0838173807387a184a1408184909840b3989174849381939783a273984387a184a14371403184a084903270983043a784a59174917381732173a073807387a154a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1655_run0 : Option (Grid 12) := box27686_30_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1655_run0_eq : (box27686_30_gram1654_left.bind (run row27686Orientation.signs 32 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198b197917481939783b1839183817387a1b781a08140818471a941973190318490b1809840b398b098b0849174b1938193b78397839183b0838173807387a184a1408184909840b3989174849381939783a273984387a184a14371403184a084903270983043a784a59174917381732173a073807387a154a1a471a37143717031)) = box27686_30_gram1655_run0 := by decide +kernel

private def box27686_30_gram1655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1655_run0.bind (run row27686Orientation.signs 32 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198b197917481939783b1839183817387a1b781a08140818471a941973190318490b1809840b398b098b0849174b1938193b78397839183b0838173807387a184a1))).map Grid.toRows)
private def box27686_30_gram1655_run32 : Option (Grid 12) := box27686_30_gram1655_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1655_run32_eq : (box27686_30_gram1655_run0.bind (run row27686Orientation.signs 32 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198b197917481939783b1839183817387a1b781a08140818471a941973190318490b1809840b398b098b0849174b1938193b78397839183b0838173807387a184a1)) = box27686_30_gram1655_run32 := by decide +kernel

private def box27686_30_gram1655_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1655_run32.bind (run row27686Orientation.signs 32 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198))).map Grid.toRows)
private def box27686_30_gram1655_run64 : Option (Grid 12) := box27686_30_gram1655_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1655_run64_eq : (box27686_30_gram1655_run32.bind (run row27686Orientation.signs 32 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198)) = box27686_30_gram1655_run64 := by decide +kernel

private def box27686_30_gram1655_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1655_run64.bind (run row27686Orientation.signs 3 0x874184b0b490))).map Grid.toRows)
private def box27686_30_gram1655_run96 : Option (Grid 12) := box27686_30_gram1655_run96Rows.map Grid.ofRows
private theorem box27686_30_gram1655_run96_eq : (box27686_30_gram1655_run64.bind (run row27686Orientation.signs 3 0x874184b0b490)) = box27686_30_gram1655_run96 := by decide +kernel

private theorem box27686_30_gram1655_run : box27686_30_gram1654_left.bind (run row27686Orientation.signs 99 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198b197917481939783b1839183817387a1b781a08140818471a941973190318490b1809840b398b098b0849174b1938193b78397839183b0838173807387a184a1408184909840b3989174849381939783a273984387a184a14371403184a084903270983043a784a59174917381732173a073807387a154a1a471a37143717031) = box27686_30_gram1655_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198b197917481939783b1839183817387a1b781a08140818471a941973190318490b1809840b398b098b0849174b1938193b78397839183b0838173807387a184a1408184909840b3989174849381939783a273984387a184a14371403184a084903270983043a784a59174917381732173a073807387a154a1a471a37143717031 box27686_30_gram1655_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198b197917481939783b1839183817387a1b781a08140818471a941973190318490b1809840b398b098b0849174b1938193b78397839183b0838173807387a184a1 box27686_30_gram1655_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198 box27686_30_gram1655_run64_eq (box27686_30_gram1655_run96_eq)))

def box27686_30_gram1655 : Tree 12 := .close 99 0x874184b0b49081738073b07287a1b781b481b2817081408184718731903180318490b098b297b197917481939783918382738173807387a1b78197318731903192a09840b198b197917481939783b1839183817387a1b781a08140818471a941973190318490b1809840b398b098b0849174b1938193b78397839183b0838173807387a184a1408184909840b3989174849381939783a273984387a184a14371403184a084903270983043a784a59174917381732173a073807387a154a1a471a37143717031
private theorem box27686_30_gram1655_checked : box27686_30_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1654_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1655_run (by decide +kernel)

private def box27686_30_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1654_right.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031))).map Grid.toRows)
private def box27686_30_gram1656_run0 : Option (Grid 12) := box27686_30_gram1656_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1656_run0_eq : (box27686_30_gram1654_right.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031)) = box27686_30_gram1656_run0 := by decide +kernel

private theorem box27686_30_gram1656_run : box27686_30_gram1654_right.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031) = box27686_30_gram1656_run0 :=
  box27686_30_gram1656_run0_eq

private def box27686_30_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1656_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1656_left : Option (Grid 12) := box27686_30_gram1656_leftRows.map Grid.ofRows
private theorem box27686_30_gram1656_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1656_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1656_left := by decide +kernel

private def box27686_30_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1656_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1656_right : Option (Grid 12) := box27686_30_gram1656_rightRows.map Grid.ofRows
private theorem box27686_30_gram1656_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1656_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1656_right := by decide +kernel

private def box27686_30_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1656_left.bind (run row27686Orientation.signs 14 0x84a0849032708173a07380737653637287a1a3715371407170313270))).map Grid.toRows)
private def box27686_30_gram1657_run0 : Option (Grid 12) := box27686_30_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1657_run0_eq : (box27686_30_gram1656_left.bind (run row27686Orientation.signs 14 0x84a0849032708173a07380737653637287a1a3715371407170313270)) = box27686_30_gram1657_run0 := by decide +kernel

private theorem box27686_30_gram1657_run : box27686_30_gram1656_left.bind (run row27686Orientation.signs 14 0x84a0849032708173a07380737653637287a1a3715371407170313270) = box27686_30_gram1657_run0 :=
  box27686_30_gram1657_run0_eq

private def box27686_30_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1657_run0 0 0 1 10 (69172133647245) false).map Grid.toRows)
private def box27686_30_gram1657_left : Option (Grid 12) := box27686_30_gram1657_leftRows.map Grid.ofRows
private theorem box27686_30_gram1657_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1657_run0 0 0 1 10 (69172133647245) false = box27686_30_gram1657_left := by decide +kernel

private def box27686_30_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1657_run0 0 0 1 10 (69172133647245) true).map Grid.toRows)
private def box27686_30_gram1657_right : Option (Grid 12) := box27686_30_gram1657_rightRows.map Grid.ofRows
private theorem box27686_30_gram1657_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1657_run0 0 0 1 10 (69172133647245) true = box27686_30_gram1657_right := by decide +kernel

private def box27686_30_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1657_left.bind (run row27686Orientation.signs 32 0xb297b7859783b58686738573763287a185a1b78192a063a886738173763287a163a8a685867385738173a6536352763287a185a152738173635287a163715371b1756175b794a974a98397838573a27352738173a07387a175a1a471a3719830))).map Grid.toRows)
private def box27686_30_gram1658_run0 : Option (Grid 12) := box27686_30_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1658_run0_eq : (box27686_30_gram1657_left.bind (run row27686Orientation.signs 32 0xb297b7859783b58686738573763287a185a1b78192a063a886738173763287a163a8a685867385738173a6536352763287a185a152738173635287a163715371b1756175b794a974a98397838573a27352738173a07387a175a1a471a3719830)) = box27686_30_gram1658_run0 := by decide +kernel

private def box27686_30_gram1658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1658_run0.bind (run row27686Orientation.signs 16 0xb297b7859783b58686738573763287a185a1b78192a063a886738173763287a1))).map Grid.toRows)
private def box27686_30_gram1658_run32 : Option (Grid 12) := box27686_30_gram1658_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1658_run32_eq : (box27686_30_gram1658_run0.bind (run row27686Orientation.signs 16 0xb297b7859783b58686738573763287a185a1b78192a063a886738173763287a1)) = box27686_30_gram1658_run32 := by decide +kernel

private theorem box27686_30_gram1658_run : box27686_30_gram1657_left.bind (run row27686Orientation.signs 48 0xb297b7859783b58686738573763287a185a1b78192a063a886738173763287a163a8a685867385738173a6536352763287a185a152738173635287a163715371b1756175b794a974a98397838573a27352738173a07387a175a1a471a3719830) = box27686_30_gram1658_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb297b7859783b58686738573763287a185a1b78192a063a886738173763287a163a8a685867385738173a6536352763287a185a152738173635287a163715371b1756175b794a974a98397838573a27352738173a07387a175a1a471a3719830 box27686_30_gram1658_run0_eq (box27686_30_gram1658_run32_eq)

private def box27686_30_gram1658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1658_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1658_left : Option (Grid 12) := box27686_30_gram1658_leftRows.map Grid.ofRows
private theorem box27686_30_gram1658_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1658_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram1658_left := by decide +kernel

private def box27686_30_gram1658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1658_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1658_right : Option (Grid 12) := box27686_30_gram1658_rightRows.map Grid.ofRows
private theorem box27686_30_gram1658_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1658_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram1658_right := by decide +kernel

private def box27686_30_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1658_left.bind (run row27686Orientation.signs 29 0x98b696a5a6758673a65398436352763287a18471537143719541327096b863a843a79174a98352739173817375a184a154a1a471a37153717031))).map Grid.toRows)
private def box27686_30_gram1659_run0 : Option (Grid 12) := box27686_30_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1659_run0_eq : (box27686_30_gram1658_left.bind (run row27686Orientation.signs 29 0x98b696a5a6758673a65398436352763287a18471537143719541327096b863a843a79174a98352739173817375a184a154a1a471a37153717031)) = box27686_30_gram1659_run0 := by decide +kernel

private theorem box27686_30_gram1659_run : box27686_30_gram1658_left.bind (run row27686Orientation.signs 29 0x98b696a5a6758673a65398436352763287a18471537143719541327096b863a843a79174a98352739173817375a184a154a1a471a37153717031) = box27686_30_gram1659_run0 :=
  box27686_30_gram1659_run0_eq

def box27686_30_gram1659 : Tree 12 := .close 29 0x98b696a5a6758673a65398436352763287a18471537143719541327096b863a843a79174a98352739173817375a184a154a1a471a37153717031
private theorem box27686_30_gram1659_checked : box27686_30_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1658_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1659_run (by decide +kernel)

private def box27686_30_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1658_right.bind (run row27686Orientation.signs 32 0x32b5b395b375b765b265b59395635263b382b562b36263527632b781b2819541218096b863a8b19782b6b1a6528661a5a685b285a675b193ba83b78397838673857382735273817321738073a6539143b3626352763287a185a1b78154715371637032709840b3a9b3a863a843a76087a685b285b175a983867385738273527381738073a6536072635287a175a184a1a471a37153717031))).map Grid.toRows)
private def box27686_30_gram1660_run0 : Option (Grid 12) := box27686_30_gram1660_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1660_run0_eq : (box27686_30_gram1658_right.bind (run row27686Orientation.signs 32 0x32b5b395b375b765b265b59395635263b382b562b36263527632b781b2819541218096b863a8b19782b6b1a6528661a5a685b285a675b193ba83b78397838673857382735273817321738073a6539143b3626352763287a185a1b78154715371637032709840b3a9b3a863a843a76087a685b285b175a983867385738273527381738073a6536072635287a175a184a1a471a37153717031)) = box27686_30_gram1660_run0 := by decide +kernel

private def box27686_30_gram1660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1660_run0.bind (run row27686Orientation.signs 32 0x32b5b395b375b765b265b59395635263b382b562b36263527632b781b2819541218096b863a8b19782b6b1a6528661a5a685b285a675b193ba83b78397838673857382735273817321738073a6539143b3626352763287a1))).map Grid.toRows)
private def box27686_30_gram1660_run32 : Option (Grid 12) := box27686_30_gram1660_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1660_run32_eq : (box27686_30_gram1660_run0.bind (run row27686Orientation.signs 32 0x32b5b395b375b765b265b59395635263b382b562b36263527632b781b2819541218096b863a8b19782b6b1a6528661a5a685b285a675b193ba83b78397838673857382735273817321738073a6539143b3626352763287a1)) = box27686_30_gram1660_run32 := by decide +kernel

private def box27686_30_gram1660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1660_run32.bind (run row27686Orientation.signs 12 0x32b5b395b375b765b265b59395635263b382b562b3626352))).map Grid.toRows)
private def box27686_30_gram1660_run64 : Option (Grid 12) := box27686_30_gram1660_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1660_run64_eq : (box27686_30_gram1660_run32.bind (run row27686Orientation.signs 12 0x32b5b395b375b765b265b59395635263b382b562b3626352)) = box27686_30_gram1660_run64 := by decide +kernel

private theorem box27686_30_gram1660_run : box27686_30_gram1658_right.bind (run row27686Orientation.signs 76 0x32b5b395b375b765b265b59395635263b382b562b36263527632b781b2819541218096b863a8b19782b6b1a6528661a5a685b285a675b193ba83b78397838673857382735273817321738073a6539143b3626352763287a185a1b78154715371637032709840b3a9b3a863a843a76087a685b285b175a983867385738273527381738073a6536072635287a175a184a1a471a37153717031) = box27686_30_gram1660_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x32b5b395b375b765b265b59395635263b382b562b36263527632b781b2819541218096b863a8b19782b6b1a6528661a5a685b285a675b193ba83b78397838673857382735273817321738073a6539143b3626352763287a185a1b78154715371637032709840b3a9b3a863a843a76087a685b285b175a983867385738273527381738073a6536072635287a175a184a1a471a37153717031 box27686_30_gram1660_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x32b5b395b375b765b265b59395635263b382b562b36263527632b781b2819541218096b863a8b19782b6b1a6528661a5a685b285a675b193ba83b78397838673857382735273817321738073a6539143b3626352763287a1 box27686_30_gram1660_run32_eq (box27686_30_gram1660_run64_eq))

def box27686_30_gram1660 : Tree 12 := .close 76 0x32b5b395b375b765b265b59395635263b382b562b36263527632b781b2819541218096b863a8b19782b6b1a6528661a5a685b285a675b193ba83b78397838673857382735273817321738073a6539143b3626352763287a185a1b78154715371637032709840b3a9b3a863a843a76087a685b285b175a983867385738273527381738073a6536072635287a175a184a1a471a37153717031
private theorem box27686_30_gram1660_checked : box27686_30_gram1660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1658_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1660_run (by decide +kernel)

def box27686_30_gram1658 : Tree 12 := .split 48 0xb297b7859783b58686738573763287a185a1b78192a063a886738173763287a163a8a685867385738173a6536352763287a185a152738173635287a163715371b1756175b794a974a98397838573a27352738173a07387a175a1a471a3719830 1 7 (-35352679045231) box27686_30_gram1659 box27686_30_gram1660
private theorem box27686_30_gram1658_checked : box27686_30_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1657_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1658_run box27686_30_gram1658_left_eq box27686_30_gram1658_right_eq box27686_30_gram1659_checked box27686_30_gram1660_checked

private def box27686_30_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1657_right.bind (run row27686Orientation.signs 32 0x8173807387a18173763287a140818490984063a8a6858673857381738073763263a88673763287a185a184a163a8a685867385738173763287a185a163a8a685867385738173763287a185a18173a653635287a185735273817387a163715371405143a761758173507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram1661_run0 : Option (Grid 12) := box27686_30_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1661_run0_eq : (box27686_30_gram1657_right.bind (run row27686Orientation.signs 32 0x8173807387a18173763287a140818490984063a8a6858673857381738073763263a88673763287a185a184a163a8a685867385738173763287a185a163a8a685867385738173763287a185a18173a653635287a185735273817387a163715371405143a761758173507387a175a154a150a1a471a371)) = box27686_30_gram1661_run0 := by decide +kernel

private def box27686_30_gram1661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1661_run0.bind (run row27686Orientation.signs 27 0x8173807387a18173763287a140818490984063a8a6858673857381738073763263a88673763287a185a184a163a8a685867385738173))).map Grid.toRows)
private def box27686_30_gram1661_run32 : Option (Grid 12) := box27686_30_gram1661_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1661_run32_eq : (box27686_30_gram1661_run0.bind (run row27686Orientation.signs 27 0x8173807387a18173763287a140818490984063a8a6858673857381738073763263a88673763287a185a184a163a8a685867385738173)) = box27686_30_gram1661_run32 := by decide +kernel

private theorem box27686_30_gram1661_run : box27686_30_gram1657_right.bind (run row27686Orientation.signs 59 0x8173807387a18173763287a140818490984063a8a6858673857381738073763263a88673763287a185a184a163a8a685867385738173763287a185a163a8a685867385738173763287a185a18173a653635287a185735273817387a163715371405143a761758173507387a175a154a150a1a471a371) = box27686_30_gram1661_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x8173807387a18173763287a140818490984063a8a6858673857381738073763263a88673763287a185a184a163a8a685867385738173763287a185a163a8a685867385738173763287a185a18173a653635287a185735273817387a163715371405143a761758173507387a175a154a150a1a471a371 box27686_30_gram1661_run0_eq (box27686_30_gram1661_run32_eq)

private def box27686_30_gram1661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1661_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1661_left : Option (Grid 12) := box27686_30_gram1661_leftRows.map Grid.ofRows
private theorem box27686_30_gram1661_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1661_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram1661_left := by decide +kernel

private def box27686_30_gram1661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1661_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1661_right : Option (Grid 12) := box27686_30_gram1661_rightRows.map Grid.ofRows
private theorem box27686_30_gram1661_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1661_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram1661_right := by decide +kernel

private def box27686_30_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1661_left.bind (run row27686Orientation.signs 29 0x98b696a5a675a9748673a6539843635276328471537143719541327096b863a843a79174a98397838673527387a175a184a1a4715471a3717031))).map Grid.toRows)
private def box27686_30_gram1662_run0 : Option (Grid 12) := box27686_30_gram1662_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1662_run0_eq : (box27686_30_gram1661_left.bind (run row27686Orientation.signs 29 0x98b696a5a675a9748673a6539843635276328471537143719541327096b863a843a79174a98397838673527387a175a184a1a4715471a3717031)) = box27686_30_gram1662_run0 := by decide +kernel

private theorem box27686_30_gram1662_run : box27686_30_gram1661_left.bind (run row27686Orientation.signs 29 0x98b696a5a675a9748673a6539843635276328471537143719541327096b863a843a79174a98397838673527387a175a184a1a4715471a3717031) = box27686_30_gram1662_run0 :=
  box27686_30_gram1662_run0_eq

def box27686_30_gram1662 : Tree 12 := .close 29 0x98b696a5a675a9748673a6539843635276328471537143719541327096b863a843a79174a98397838673527387a175a184a1a4715471a3717031
private theorem box27686_30_gram1662_checked : box27686_30_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1661_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1662_run (by decide +kernel)

private def box27686_30_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1661_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661a5a68596756175978386738573817380736352763287a185a1537195413270984096b863a8a68586738573527381738073a6539143635287a175a184a154a1a4718471a37153714371407170319840))).map Grid.toRows)
private def box27686_30_gram1663_run0 : Option (Grid 12) := box27686_30_gram1663_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1663_run0_eq : (box27686_30_gram1661_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661a5a68596756175978386738573817380736352763287a185a1537195413270984096b863a8a68586738573527381738073a6539143635287a175a184a154a1a4718471a37153714371407170319840)) = box27686_30_gram1663_run0 := by decide +kernel

private def box27686_30_gram1663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1663_run0.bind (run row27686Orientation.signs 14 0x70627681608186b996b898b661a5a685967561759783867385738173))).map Grid.toRows)
private def box27686_30_gram1663_run32 : Option (Grid 12) := box27686_30_gram1663_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1663_run32_eq : (box27686_30_gram1663_run0.bind (run row27686Orientation.signs 14 0x70627681608186b996b898b661a5a685967561759783867385738173)) = box27686_30_gram1663_run32 := by decide +kernel

private theorem box27686_30_gram1663_run : box27686_30_gram1661_right.bind (run row27686Orientation.signs 46 0x70627681608186b996b898b661a5a68596756175978386738573817380736352763287a185a1537195413270984096b863a8a68586738573527381738073a6539143635287a175a184a154a1a4718471a37153714371407170319840) = box27686_30_gram1663_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x70627681608186b996b898b661a5a68596756175978386738573817380736352763287a185a1537195413270984096b863a8a68586738573527381738073a6539143635287a175a184a154a1a4718471a37153714371407170319840 box27686_30_gram1663_run0_eq (box27686_30_gram1663_run32_eq)

def box27686_30_gram1663 : Tree 12 := .close 46 0x70627681608186b996b898b661a5a68596756175978386738573817380736352763287a185a1537195413270984096b863a8a68586738573527381738073a6539143635287a175a184a154a1a4718471a37153714371407170319840
private theorem box27686_30_gram1663_checked : box27686_30_gram1663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1661_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1663_run (by decide +kernel)

def box27686_30_gram1661 : Tree 12 := .split 59 0x8173807387a18173763287a140818490984063a8a6858673857381738073763263a88673763287a185a184a163a8a685867385738173763287a185a163a8a685867385738173763287a185a18173a653635287a185735273817387a163715371405143a761758173507387a175a154a150a1a471a371 1 7 (-35352679045231) box27686_30_gram1662 box27686_30_gram1663
private theorem box27686_30_gram1661_checked : box27686_30_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1657_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1661_run box27686_30_gram1661_left_eq box27686_30_gram1661_right_eq box27686_30_gram1662_checked box27686_30_gram1663_checked

def box27686_30_gram1657 : Tree 12 := .split 14 0x84a0849032708173a07380737653637287a1a3715371407170313270 1 10 (69172133647245) box27686_30_gram1658 box27686_30_gram1661
private theorem box27686_30_gram1657_checked : box27686_30_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1656_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1657_run box27686_30_gram1657_left_eq box27686_30_gram1657_right_eq box27686_30_gram1658_checked box27686_30_gram1661_checked

private def box27686_30_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1656_right.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_30_gram1664_run0 : Option (Grid 12) := box27686_30_gram1664_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1664_run0_eq : (box27686_30_gram1656_right.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_30_gram1664_run0 := by decide +kernel

private theorem box27686_30_gram1664_run : box27686_30_gram1656_right.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_30_gram1664_run0 :=
  box27686_30_gram1664_run0_eq

private def box27686_30_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1664_run0 0 0 1 10 (69172133647245) false).map Grid.toRows)
private def box27686_30_gram1664_left : Option (Grid 12) := box27686_30_gram1664_leftRows.map Grid.ofRows
private theorem box27686_30_gram1664_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1664_run0 0 0 1 10 (69172133647245) false = box27686_30_gram1664_left := by decide +kernel

private def box27686_30_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1664_run0 0 0 1 10 (69172133647245) true).map Grid.toRows)
private def box27686_30_gram1664_right : Option (Grid 12) := box27686_30_gram1664_rightRows.map Grid.ofRows
private theorem box27686_30_gram1664_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1664_run0 0 0 1 10 (69172133647245) true = box27686_30_gram1664_right := by decide +kernel

private def box27686_30_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1664_left.bind (run row27686Orientation.signs 19 0x983064a58073a65363525273817387a15371403143a7a6756175817387a175a184a1a471a371))).map Grid.toRows)
private def box27686_30_gram1665_run0 : Option (Grid 12) := box27686_30_gram1665_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1665_run0_eq : (box27686_30_gram1664_left.bind (run row27686Orientation.signs 19 0x983064a58073a65363525273817387a15371403143a7a6756175817387a175a184a1a471a371)) = box27686_30_gram1665_run0 := by decide +kernel

private theorem box27686_30_gram1665_run : box27686_30_gram1664_left.bind (run row27686Orientation.signs 19 0x983064a58073a65363525273817387a15371403143a7a6756175817387a175a184a1a471a371) = box27686_30_gram1665_run0 :=
  box27686_30_gram1665_run0_eq

private def box27686_30_gram1665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1665_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1665_left : Option (Grid 12) := box27686_30_gram1665_leftRows.map Grid.ofRows
private theorem box27686_30_gram1665_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1665_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1665_left := by decide +kernel

private def box27686_30_gram1665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1665_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1665_right : Option (Grid 12) := box27686_30_gram1665_rightRows.map Grid.ofRows
private theorem box27686_30_gram1665_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1665_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1665_right := by decide +kernel

private def box27686_30_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1665_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867397539843763287a184716371437195416370327096b843a7617560849174978391838673917381736453984360726352763287a175a184a154a1a471547163715371437170318490))).map Grid.toRows)
private def box27686_30_gram1666_run0 : Option (Grid 12) := box27686_30_gram1666_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1666_run0_eq : (box27686_30_gram1665_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867397539843763287a184716371437195416370327096b843a7617560849174978391838673917381736453984360726352763287a175a184a154a1a471547163715371437170318490)) = box27686_30_gram1666_run0 := by decide +kernel

private def box27686_30_gram1666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1666_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696759783867397539843763287a1))).map Grid.toRows)
private def box27686_30_gram1666_run32 : Option (Grid 12) := box27686_30_gram1666_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1666_run32_eq : (box27686_30_gram1666_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696759783867397539843763287a1)) = box27686_30_gram1666_run32 := by decide +kernel

private theorem box27686_30_gram1666_run : box27686_30_gram1665_left.bind (run row27686Orientation.signs 42 0x86b996b898b696759783867397539843763287a184716371437195416370327096b843a7617560849174978391838673917381736453984360726352763287a175a184a154a1a471547163715371437170318490) = box27686_30_gram1666_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696759783867397539843763287a184716371437195416370327096b843a7617560849174978391838673917381736453984360726352763287a175a184a154a1a471547163715371437170318490 box27686_30_gram1666_run0_eq (box27686_30_gram1666_run32_eq)

def box27686_30_gram1666 : Tree 12 := .close 42 0x86b996b898b696759783867397539843763287a184716371437195416370327096b843a7617560849174978391838673917381736453984360726352763287a175a184a154a1a471547163715371437170318490
private theorem box27686_30_gram1666_checked : box27686_30_gram1666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1665_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1666_run (by decide +kernel)

private def box27686_30_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1665_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386736352763287a19541983196b863a85286a68586738573827352738173a65391436352763287a185a1547163715371327043a7617585735273817387a175a1a371537143717031))).map Grid.toRows)
private def box27686_30_gram1667_run0 : Option (Grid 12) := box27686_30_gram1667_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1667_run0_eq : (box27686_30_gram1665_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386736352763287a19541983196b863a85286a68586738573827352738173a65391436352763287a185a1547163715371327043a7617585735273817387a175a1a371537143717031)) = box27686_30_gram1667_run0 := by decide +kernel

private def box27686_30_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1667_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675978386736352763287a1))).map Grid.toRows)
private def box27686_30_gram1667_run32 : Option (Grid 12) := box27686_30_gram1667_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1667_run32_eq : (box27686_30_gram1667_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675978386736352763287a1)) = box27686_30_gram1667_run32 := by decide +kernel

private theorem box27686_30_gram1667_run : box27686_30_gram1665_right.bind (run row27686Orientation.signs 41 0x86b996b898b69675978386736352763287a19541983196b863a85286a68586738573827352738173a65391436352763287a185a1547163715371327043a7617585735273817387a175a1a371537143717031) = box27686_30_gram1667_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b69675978386736352763287a19541983196b863a85286a68586738573827352738173a65391436352763287a185a1547163715371327043a7617585735273817387a175a1a371537143717031 box27686_30_gram1667_run0_eq (box27686_30_gram1667_run32_eq)

def box27686_30_gram1667 : Tree 12 := .close 41 0x86b996b898b69675978386736352763287a19541983196b863a85286a68586738573827352738173a65391436352763287a185a1547163715371327043a7617585735273817387a175a1a371537143717031
private theorem box27686_30_gram1667_checked : box27686_30_gram1667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1665_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1667_run (by decide +kernel)

def box27686_30_gram1665 : Tree 12 := .split 19 0x983064a58073a65363525273817387a15371403143a7a6756175817387a175a184a1a471a371 1 7 (-35352679045231) box27686_30_gram1666 box27686_30_gram1667
private theorem box27686_30_gram1665_checked : box27686_30_gram1665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1664_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1665_run box27686_30_gram1665_left_eq box27686_30_gram1665_right_eq box27686_30_gram1666_checked box27686_30_gram1667_checked

private def box27686_30_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1664_right.bind (run row27686Orientation.signs 13 0x8173807387a1817387a15273817387a153716175817387a175a1))).map Grid.toRows)
private def box27686_30_gram1668_run0 : Option (Grid 12) := box27686_30_gram1668_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1668_run0_eq : (box27686_30_gram1664_right.bind (run row27686Orientation.signs 13 0x8173807387a1817387a15273817387a153716175817387a175a1)) = box27686_30_gram1668_run0 := by decide +kernel

private theorem box27686_30_gram1668_run : box27686_30_gram1664_right.bind (run row27686Orientation.signs 13 0x8173807387a1817387a15273817387a153716175817387a175a1) = box27686_30_gram1668_run0 :=
  box27686_30_gram1668_run0_eq

private def box27686_30_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1668_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1668_left : Option (Grid 12) := box27686_30_gram1668_leftRows.map Grid.ofRows
private theorem box27686_30_gram1668_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1668_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1668_left := by decide +kernel

private def box27686_30_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1668_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1668_right : Option (Grid 12) := box27686_30_gram1668_rightRows.map Grid.ofRows
private theorem box27686_30_gram1668_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1668_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1668_right := by decide +kernel

private def box27686_30_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1668_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597838673975398436352763287a1847163715371437195416370327096b843a76175917497839183867352739173817360726352763287a175a184a154a1a471a37163715371703184909830))).map Grid.toRows)
private def box27686_30_gram1669_run0 : Option (Grid 12) := box27686_30_gram1669_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1669_run0_eq : (box27686_30_gram1668_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597838673975398436352763287a1847163715371437195416370327096b843a76175917497839183867352739173817360726352763287a175a184a154a1a471a37163715371703184909830)) = box27686_30_gram1669_run0 := by decide +kernel

private def box27686_30_gram1669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1669_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675978386739753984363527632))).map Grid.toRows)
private def box27686_30_gram1669_run32 : Option (Grid 12) := box27686_30_gram1669_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1669_run32_eq : (box27686_30_gram1669_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675978386739753984363527632)) = box27686_30_gram1669_run32 := by decide +kernel

private theorem box27686_30_gram1669_run : box27686_30_gram1668_left.bind (run row27686Orientation.signs 42 0x86b996b898b6967597838673975398436352763287a1847163715371437195416370327096b843a76175917497839183867352739173817360726352763287a175a184a154a1a471a37163715371703184909830) = box27686_30_gram1669_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967597838673975398436352763287a1847163715371437195416370327096b843a76175917497839183867352739173817360726352763287a175a184a154a1a471a37163715371703184909830 box27686_30_gram1669_run0_eq (box27686_30_gram1669_run32_eq)

def box27686_30_gram1669 : Tree 12 := .close 42 0x86b996b898b6967597838673975398436352763287a1847163715371437195416370327096b843a76175917497839183867352739173817360726352763287a175a184a154a1a471a37163715371703184909830
private theorem box27686_30_gram1669_checked : box27686_30_gram1669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1668_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1669_run (by decide +kernel)

private def box27686_30_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1668_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978386736352763287a19541984096b863a85286a685867385738273527381738073a65391436352763287a185a184a18471547163715371405150313270983043a7617585735273817380735073635287a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram1670_run0 : Option (Grid 12) := box27686_30_gram1670_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1670_run0_eq : (box27686_30_gram1668_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978386736352763287a19541984096b863a85286a685867385738273527381738073a65391436352763287a185a184a18471547163715371405150313270983043a7617585735273817380735073635287a175a154a1a471a371537143717031)) = box27686_30_gram1670_run0 := by decide +kernel

private def box27686_30_gram1670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1670_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675978386736352763287a19541984096b863a85286a68586738573827352738173))).map Grid.toRows)
private def box27686_30_gram1670_run32 : Option (Grid 12) := box27686_30_gram1670_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1670_run32_eq : (box27686_30_gram1670_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675978386736352763287a19541984096b863a85286a68586738573827352738173)) = box27686_30_gram1670_run32 := by decide +kernel

private theorem box27686_30_gram1670_run : box27686_30_gram1668_right.bind (run row27686Orientation.signs 53 0x63b996b8b39898b69675978386736352763287a19541984096b863a85286a685867385738273527381738073a65391436352763287a185a184a18471547163715371405150313270983043a7617585735273817380735073635287a175a154a1a471a371537143717031) = box27686_30_gram1670_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b69675978386736352763287a19541984096b863a85286a685867385738273527381738073a65391436352763287a185a184a18471547163715371405150313270983043a7617585735273817380735073635287a175a154a1a471a371537143717031 box27686_30_gram1670_run0_eq (box27686_30_gram1670_run32_eq)

def box27686_30_gram1670 : Tree 12 := .close 53 0x63b996b8b39898b69675978386736352763287a19541984096b863a85286a685867385738273527381738073a65391436352763287a185a184a18471547163715371405150313270983043a7617585735273817380735073635287a175a154a1a471a371537143717031
private theorem box27686_30_gram1670_checked : box27686_30_gram1670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1668_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1670_run (by decide +kernel)

def box27686_30_gram1668 : Tree 12 := .split 13 0x8173807387a1817387a15273817387a153716175817387a175a1 1 7 (-35352679045231) box27686_30_gram1669 box27686_30_gram1670
private theorem box27686_30_gram1668_checked : box27686_30_gram1668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1664_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1668_run box27686_30_gram1668_left_eq box27686_30_gram1668_right_eq box27686_30_gram1669_checked box27686_30_gram1670_checked

def box27686_30_gram1664 : Tree 12 := .split 3 0x637232707031 1 10 (69172133647245) box27686_30_gram1665 box27686_30_gram1668
private theorem box27686_30_gram1664_checked : box27686_30_gram1664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1656_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1664_run box27686_30_gram1664_left_eq box27686_30_gram1664_right_eq box27686_30_gram1665_checked box27686_30_gram1668_checked

def box27686_30_gram1656 : Tree 12 := .split 5 0x7653637275a1a4717031 3 7 (86332350202833) box27686_30_gram1657 box27686_30_gram1664
private theorem box27686_30_gram1656_checked : box27686_30_gram1656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1654_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1656_run box27686_30_gram1656_left_eq box27686_30_gram1656_right_eq box27686_30_gram1657_checked box27686_30_gram1664_checked

def box27686_30_gram1654 : Tree 12 := .split 4 0x97839830807387a1 1 7 (-40828986136859) box27686_30_gram1655 box27686_30_gram1656
theorem box27686_30_gram1654_checked : box27686_30_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1642_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1654_run box27686_30_gram1654_left_eq box27686_30_gram1654_right_eq box27686_30_gram1655_checked box27686_30_gram1656_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
