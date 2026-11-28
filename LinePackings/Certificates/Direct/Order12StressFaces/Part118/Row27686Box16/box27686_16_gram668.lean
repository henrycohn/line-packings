module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram667_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031))).map Grid.toRows)
private def box27686_16_gram668_run0 : Option (Grid 12) := box27686_16_gram668_run0Rows.map Grid.ofRows
private theorem box27686_16_gram668_run0_eq : (box27686_16_gram667_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031)) = box27686_16_gram668_run0 := by decide +kernel

private theorem box27686_16_gram668_run : box27686_16_gram667_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031) = box27686_16_gram668_run0 :=
  box27686_16_gram668_run0_eq

private def box27686_16_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram668_run0 0 0 1 7 (-45318166141761) false).map Grid.toRows)
private def box27686_16_gram668_left : Option (Grid 12) := box27686_16_gram668_leftRows.map Grid.ofRows
private theorem box27686_16_gram668_left_eq : splitChild? row27686Orientation.signs box27686_16_gram668_run0 0 0 1 7 (-45318166141761) false = box27686_16_gram668_left := by decide +kernel

private def box27686_16_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram668_run0 0 0 1 7 (-45318166141761) true).map Grid.toRows)
private def box27686_16_gram668_right : Option (Grid 12) := box27686_16_gram668_rightRows.map Grid.ofRows
private theorem box27686_16_gram668_right_eq : splitChild? row27686Orientation.signs box27686_16_gram668_run0 0 0 1 7 (-45318166141761) true = box27686_16_gram668_right := by decide +kernel

private def box27686_16_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram668_left.bind (run row27686Orientation.signs 9 0x321021732130321021737032213032102173))).map Grid.toRows)
private def box27686_16_gram669_run0 : Option (Grid 12) := box27686_16_gram669_run0Rows.map Grid.ofRows
private theorem box27686_16_gram669_run0_eq : (box27686_16_gram668_left.bind (run row27686Orientation.signs 9 0x321021732130321021737032213032102173)) = box27686_16_gram669_run0 := by decide +kernel

private theorem box27686_16_gram669_run : box27686_16_gram668_left.bind (run row27686Orientation.signs 9 0x321021732130321021737032213032102173) = box27686_16_gram669_run0 :=
  box27686_16_gram669_run0_eq

private def box27686_16_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram669_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram669_left : Option (Grid 12) := box27686_16_gram669_leftRows.map Grid.ofRows
private theorem box27686_16_gram669_left_eq : splitChild? row27686Orientation.signs box27686_16_gram669_run0 0 0 1 10 (91492429629098) false = box27686_16_gram669_left := by decide +kernel

private def box27686_16_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram669_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram669_right : Option (Grid 12) := box27686_16_gram669_rightRows.map Grid.ofRows
private theorem box27686_16_gram669_right_eq : splitChild? row27686Orientation.signs box27686_16_gram669_run0 0 0 1 10 (91492429629098) true = box27686_16_gram669_right := by decide +kernel

private def box27686_16_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram669_left.bind (run row27686Orientation.signs 32 0xb193978387a18091b3989173817387a19810917497838173807387a1439180919810917497838173807387a1981091749783984084a78173807387a18471817387a175a1a471))).map Grid.toRows)
private def box27686_16_gram670_run0 : Option (Grid 12) := box27686_16_gram670_run0Rows.map Grid.ofRows
private theorem box27686_16_gram670_run0_eq : (box27686_16_gram669_left.bind (run row27686Orientation.signs 32 0xb193978387a18091b3989173817387a19810917497838173807387a1439180919810917497838173807387a1981091749783984084a78173807387a18471817387a175a1a471)) = box27686_16_gram670_run0 := by decide +kernel

private def box27686_16_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram670_run0.bind (run row27686Orientation.signs 3 0xb193978387a1))).map Grid.toRows)
private def box27686_16_gram670_run32 : Option (Grid 12) := box27686_16_gram670_run32Rows.map Grid.ofRows
private theorem box27686_16_gram670_run32_eq : (box27686_16_gram670_run0.bind (run row27686Orientation.signs 3 0xb193978387a1)) = box27686_16_gram670_run32 := by decide +kernel

private theorem box27686_16_gram670_run : box27686_16_gram669_left.bind (run row27686Orientation.signs 35 0xb193978387a18091b3989173817387a19810917497838173807387a1439180919810917497838173807387a1981091749783984084a78173807387a18471817387a175a1a471) = box27686_16_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb193978387a18091b3989173817387a19810917497838173807387a1439180919810917497838173807387a1981091749783984084a78173807387a18471817387a175a1a471 box27686_16_gram670_run0_eq (box27686_16_gram670_run32_eq)

private def box27686_16_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram670_run32 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram670_left : Option (Grid 12) := box27686_16_gram670_leftRows.map Grid.ofRows
private theorem box27686_16_gram670_left_eq : splitChild? row27686Orientation.signs box27686_16_gram670_run32 0 0 3 7 (27866141072741) false = box27686_16_gram670_left := by decide +kernel

private def box27686_16_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram670_run32 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram670_right : Option (Grid 12) := box27686_16_gram670_rightRows.map Grid.ofRows
private theorem box27686_16_gram670_right_eq : splitChild? row27686Orientation.signs box27686_16_gram670_run32 0 0 3 7 (27866141072741) true = box27686_16_gram670_right := by decide +kernel

private def box27686_16_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram670_left.bind (run row27686Orientation.signs 32 0x52b6b265b284b573b2738273527387a175a1b781b481847153718741423184908230213098103210b398b198b7947194b184917497839173817321738073703287a1809190314031849021309810321091749783917381732173807370324371))).map Grid.toRows)
private def box27686_16_gram671_run0 : Option (Grid 12) := box27686_16_gram671_run0Rows.map Grid.ofRows
private theorem box27686_16_gram671_run0_eq : (box27686_16_gram670_left.bind (run row27686Orientation.signs 32 0x52b6b265b284b573b2738273527387a175a1b781b481847153718741423184908230213098103210b398b198b7947194b184917497839173817321738073703287a1809190314031849021309810321091749783917381732173807370324371)) = box27686_16_gram671_run0 := by decide +kernel

private def box27686_16_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram671_run0.bind (run row27686Orientation.signs 16 0x52b6b265b284b573b2738273527387a175a1b781b48184715371874142318490))).map Grid.toRows)
private def box27686_16_gram671_run32 : Option (Grid 12) := box27686_16_gram671_run32Rows.map Grid.ofRows
private theorem box27686_16_gram671_run32_eq : (box27686_16_gram671_run0.bind (run row27686Orientation.signs 16 0x52b6b265b284b573b2738273527387a175a1b781b48184715371874142318490)) = box27686_16_gram671_run32 := by decide +kernel

private theorem box27686_16_gram671_run : box27686_16_gram670_left.bind (run row27686Orientation.signs 48 0x52b6b265b284b573b2738273527387a175a1b781b481847153718741423184908230213098103210b398b198b7947194b184917497839173817321738073703287a1809190314031849021309810321091749783917381732173807370324371) = box27686_16_gram671_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b265b284b573b2738273527387a175a1b781b481847153718741423184908230213098103210b398b198b7947194b184917497839173817321738073703287a1809190314031849021309810321091749783917381732173807370324371 box27686_16_gram671_run0_eq (box27686_16_gram671_run32_eq)

def box27686_16_gram671 : Tree 12 := .close 48 0x52b6b265b284b573b2738273527387a175a1b781b481847153718741423184908230213098103210b398b198b7947194b184917497839173817321738073703287a1809190314031849021309810321091749783917381732173807370324371
private theorem box27686_16_gram671_checked : box27686_16_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram670_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram671_run (by decide +kernel)

private def box27686_16_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram670_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b75387a175a18791b781b48184715371874197314231849021303210b398b198b7947194849381939783917387a190314031213098109174978381732173807343717031))).map Grid.toRows)
private def box27686_16_gram672_run0 : Option (Grid 12) := box27686_16_gram672_run0Rows.map Grid.ofRows
private theorem box27686_16_gram672_run0_eq : (box27686_16_gram670_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b75387a175a18791b781b48184715371874197314231849021303210b398b198b7947194849381939783917387a190314031213098109174978381732173807343717031)) = box27686_16_gram672_run0 := by decide +kernel

private def box27686_16_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram672_run0.bind (run row27686Orientation.signs 8 0x52b6b284b573b27382735273b75387a1))).map Grid.toRows)
private def box27686_16_gram672_run32 : Option (Grid 12) := box27686_16_gram672_run32Rows.map Grid.ofRows
private theorem box27686_16_gram672_run32_eq : (box27686_16_gram672_run0.bind (run row27686Orientation.signs 8 0x52b6b284b573b27382735273b75387a1)) = box27686_16_gram672_run32 := by decide +kernel

private theorem box27686_16_gram672_run : box27686_16_gram670_right.bind (run row27686Orientation.signs 40 0x52b6b284b573b27382735273b75387a175a18791b781b48184715371874197314231849021303210b398b198b7947194849381939783917387a190314031213098109174978381732173807343717031) = box27686_16_gram672_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b284b573b27382735273b75387a175a18791b781b48184715371874197314231849021303210b398b198b7947194849381939783917387a190314031213098109174978381732173807343717031 box27686_16_gram672_run0_eq (box27686_16_gram672_run32_eq)

def box27686_16_gram672 : Tree 12 := .close 40 0x52b6b284b573b27382735273b75387a175a18791b781b48184715371874197314231849021303210b398b198b7947194849381939783917387a190314031213098109174978381732173807343717031
private theorem box27686_16_gram672_checked : box27686_16_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram670_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram672_run (by decide +kernel)

def box27686_16_gram670 : Tree 12 := .split 35 0xb193978387a18091b3989173817387a19810917497838173807387a1439180919810917497838173807387a1981091749783984084a78173807387a18471817387a175a1a471 3 7 (27866141072741) box27686_16_gram671 box27686_16_gram672
private theorem box27686_16_gram670_checked : box27686_16_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram669_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram670_run box27686_16_gram670_left_eq box27686_16_gram670_right_eq box27686_16_gram671_checked box27686_16_gram672_checked

private def box27686_16_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram669_right.bind (run row27686Orientation.signs 5 0x43a787a375a1a471a371))).map Grid.toRows)
private def box27686_16_gram673_run0 : Option (Grid 12) := box27686_16_gram673_run0Rows.map Grid.ofRows
private theorem box27686_16_gram673_run0_eq : (box27686_16_gram669_right.bind (run row27686Orientation.signs 5 0x43a787a375a1a471a371)) = box27686_16_gram673_run0 := by decide +kernel

private theorem box27686_16_gram673_run : box27686_16_gram669_right.bind (run row27686Orientation.signs 5 0x43a787a375a1a471a371) = box27686_16_gram673_run0 :=
  box27686_16_gram673_run0_eq

private def box27686_16_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram673_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram673_left : Option (Grid 12) := box27686_16_gram673_leftRows.map Grid.ofRows
private theorem box27686_16_gram673_left_eq : splitChild? row27686Orientation.signs box27686_16_gram673_run0 0 0 3 7 (27866141072741) false = box27686_16_gram673_left := by decide +kernel

private def box27686_16_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram673_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram673_right : Option (Grid 12) := box27686_16_gram673_rightRows.map Grid.ofRows
private theorem box27686_16_gram673_right_eq : splitChild? row27686Orientation.signs box27686_16_gram673_run0 0 0 3 7 (27866141072741) true = box27686_16_gram673_right := by decide +kernel

private def box27686_16_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram673_left.bind (run row27686Orientation.signs 32 0x91748493978352739173817387a19840321084939783817321738073843287a1984021303210849382738173217380738432703287a14231984021303210847382738173217380736372213032102173703287a184714031213032108173217387a1537143717031))).map Grid.toRows)
private def box27686_16_gram674_run0 : Option (Grid 12) := box27686_16_gram674_run0Rows.map Grid.ofRows
private theorem box27686_16_gram674_run0_eq : (box27686_16_gram673_left.bind (run row27686Orientation.signs 32 0x91748493978352739173817387a19840321084939783817321738073843287a1984021303210849382738173217380738432703287a14231984021303210847382738173217380736372213032102173703287a184714031213032108173217387a1537143717031)) = box27686_16_gram674_run0 := by decide +kernel

private def box27686_16_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram674_run0.bind (run row27686Orientation.signs 20 0x91748493978352739173817387a19840321084939783817321738073843287a19840213032108493))).map Grid.toRows)
private def box27686_16_gram674_run32 : Option (Grid 12) := box27686_16_gram674_run32Rows.map Grid.ofRows
private theorem box27686_16_gram674_run32_eq : (box27686_16_gram674_run0.bind (run row27686Orientation.signs 20 0x91748493978352739173817387a19840321084939783817321738073843287a19840213032108493)) = box27686_16_gram674_run32 := by decide +kernel

private theorem box27686_16_gram674_run : box27686_16_gram673_left.bind (run row27686Orientation.signs 52 0x91748493978352739173817387a19840321084939783817321738073843287a1984021303210849382738173217380738432703287a14231984021303210847382738173217380736372213032102173703287a184714031213032108173217387a1537143717031) = box27686_16_gram674_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x91748493978352739173817387a19840321084939783817321738073843287a1984021303210849382738173217380738432703287a14231984021303210847382738173217380736372213032102173703287a184714031213032108173217387a1537143717031 box27686_16_gram674_run0_eq (box27686_16_gram674_run32_eq)

private def box27686_16_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram674_run32 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram674_left : Option (Grid 12) := box27686_16_gram674_leftRows.map Grid.ofRows
private theorem box27686_16_gram674_left_eq : splitChild? row27686Orientation.signs box27686_16_gram674_run32 0 0 1 7 (-56861732013596) false = box27686_16_gram674_left := by decide +kernel

private def box27686_16_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram674_run32 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram674_right : Option (Grid 12) := box27686_16_gram674_rightRows.map Grid.ofRows
private theorem box27686_16_gram674_right_eq : splitChild? row27686Orientation.signs box27686_16_gram674_run32 0 0 1 7 (-56861732013596) true = box27686_16_gram674_right := by decide +kernel

private def box27686_16_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram674_left.bind (run row27686Orientation.signs 32 0x964364929672647263727691967197314231321063b961a996b8b39861a5a685a9749174a983978398738573927391732173a6537653635287a185715371874197318621321061a592749174849397838273527381732173a6539843635287a175a19871a4718471a371537143719731))).map Grid.toRows)
private def box27686_16_gram675_run0 : Option (Grid 12) := box27686_16_gram675_run0Rows.map Grid.ofRows
private theorem box27686_16_gram675_run0_eq : (box27686_16_gram674_left.bind (run row27686Orientation.signs 32 0x964364929672647263727691967197314231321063b961a996b8b39861a5a685a9749174a983978398738573927391732173a6537653635287a185715371874197318621321061a592749174849397838273527381732173a6539843635287a175a19871a4718471a371537143719731)) = box27686_16_gram675_run0 := by decide +kernel

private def box27686_16_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram675_run0.bind (run row27686Orientation.signs 24 0x964364929672647263727691967197314231321063b961a996b8b39861a5a685a9749174a98397839873857392739173))).map Grid.toRows)
private def box27686_16_gram675_run32 : Option (Grid 12) := box27686_16_gram675_run32Rows.map Grid.ofRows
private theorem box27686_16_gram675_run32_eq : (box27686_16_gram675_run0.bind (run row27686Orientation.signs 24 0x964364929672647263727691967197314231321063b961a996b8b39861a5a685a9749174a98397839873857392739173)) = box27686_16_gram675_run32 := by decide +kernel

private theorem box27686_16_gram675_run : box27686_16_gram674_left.bind (run row27686Orientation.signs 56 0x964364929672647263727691967197314231321063b961a996b8b39861a5a685a9749174a983978398738573927391732173a6537653635287a185715371874197318621321061a592749174849397838273527381732173a6539843635287a175a19871a4718471a371537143719731) = box27686_16_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x964364929672647263727691967197314231321063b961a996b8b39861a5a685a9749174a983978398738573927391732173a6537653635287a185715371874197318621321061a592749174849397838273527381732173a6539843635287a175a19871a4718471a371537143719731 box27686_16_gram675_run0_eq (box27686_16_gram675_run32_eq)

def box27686_16_gram675 : Tree 12 := .close 56 0x964364929672647263727691967197314231321063b961a996b8b39861a5a685a9749174a983978398738573927391732173a6537653635287a185715371874197318621321061a592749174849397838273527381732173a6539843635287a175a19871a4718471a371537143719731
private theorem box27686_16_gram675_checked : box27686_16_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram674_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram675_run (by decide +kernel)

private def box27686_16_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram674_right.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a5917497838273817387a184714031a621862198402130321061a58493a273817321738073a6537653635287a184a1a471a37153714371))).map Grid.toRows)
private def box27686_16_gram676_run0 : Option (Grid 12) := box27686_16_gram676_run0Rows.map Grid.ofRows
private theorem box27686_16_gram676_run0_eq : (box27686_16_gram674_right.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a5917497838273817387a184714031a621862198402130321061a58493a273817321738073a6537653635287a184a1a471a37153714371)) = box27686_16_gram676_run0 := by decide +kernel

private def box27686_16_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram676_run0.bind (run row27686Orientation.signs 3 0x98b696719731))).map Grid.toRows)
private def box27686_16_gram676_run32 : Option (Grid 12) := box27686_16_gram676_run32Rows.map Grid.ofRows
private theorem box27686_16_gram676_run32_eq : (box27686_16_gram676_run0.bind (run row27686Orientation.signs 3 0x98b696719731)) = box27686_16_gram676_run32 := by decide +kernel

private theorem box27686_16_gram676_run : box27686_16_gram674_right.bind (run row27686Orientation.signs 35 0x98b69671973186217621984096b861a5917497838273817387a184714031a621862198402130321061a58493a273817321738073a6537653635287a184a1a471a37153714371) = box27686_16_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69671973186217621984096b861a5917497838273817387a184714031a621862198402130321061a58493a273817321738073a6537653635287a184a1a471a37153714371 box27686_16_gram676_run0_eq (box27686_16_gram676_run32_eq)

def box27686_16_gram676 : Tree 12 := .close 35 0x98b69671973186217621984096b861a5917497838273817387a184714031a621862198402130321061a58493a273817321738073a6537653635287a184a1a471a37153714371
private theorem box27686_16_gram676_checked : box27686_16_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram676_run (by decide +kernel)

def box27686_16_gram674 : Tree 12 := .split 52 0x91748493978352739173817387a19840321084939783817321738073843287a1984021303210849382738173217380738432703287a14231984021303210847382738173217380736372213032102173703287a184714031213032108173217387a1537143717031 1 7 (-56861732013596) box27686_16_gram675 box27686_16_gram676
private theorem box27686_16_gram674_checked : box27686_16_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram674_run box27686_16_gram674_left_eq box27686_16_gram674_right_eq box27686_16_gram675_checked box27686_16_gram676_checked

private def box27686_16_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram673_right.bind (run row27686Orientation.signs 27 0x21303210849397838473817387a1984021303210847381732173807387a1817387a1817387a1817387a184714031817387a143717031))).map Grid.toRows)
private def box27686_16_gram677_run0 : Option (Grid 12) := box27686_16_gram677_run0Rows.map Grid.ofRows
private theorem box27686_16_gram677_run0_eq : (box27686_16_gram673_right.bind (run row27686Orientation.signs 27 0x21303210849397838473817387a1984021303210847381732173807387a1817387a1817387a1817387a184714031817387a143717031)) = box27686_16_gram677_run0 := by decide +kernel

private theorem box27686_16_gram677_run : box27686_16_gram673_right.bind (run row27686Orientation.signs 27 0x21303210849397838473817387a1984021303210847381732173807387a1817387a1817387a1817387a184714031817387a143717031) = box27686_16_gram677_run0 :=
  box27686_16_gram677_run0_eq

private def box27686_16_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram677_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram677_left : Option (Grid 12) := box27686_16_gram677_leftRows.map Grid.ofRows
private theorem box27686_16_gram677_left_eq : splitChild? row27686Orientation.signs box27686_16_gram677_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram677_left := by decide +kernel

private def box27686_16_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram677_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram677_right : Option (Grid 12) := box27686_16_gram677_rightRows.map Grid.ofRows
private theorem box27686_16_gram677_right_eq : splitChild? row27686Orientation.signs box27686_16_gram677_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram677_right := by decide +kernel

private def box27686_16_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram677_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273b781b4818471874142313210b398b198b794b1849174b19397838173217387a18471874198403210b398917484939783987381732173807387a1809184715371874197314031981032109174849397838473527391738173217387a14371703198403210))).map Grid.toRows)
private def box27686_16_gram678_run0 : Option (Grid 12) := box27686_16_gram678_run0Rows.map Grid.ofRows
private theorem box27686_16_gram678_run0_eq : (box27686_16_gram677_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273b781b4818471874142313210b398b198b794b1849174b19397838173217387a18471874198403210b398917484939783987381732173807387a1809184715371874197314031981032109174849397838473527391738173217387a14371703198403210)) = box27686_16_gram678_run0 := by decide +kernel

private def box27686_16_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram678_run0.bind (run row27686Orientation.signs 23 0x52b6b284b573b2738273b781b4818471874142313210b398b198b794b1849174b19397838173217387a184718741))).map Grid.toRows)
private def box27686_16_gram678_run32 : Option (Grid 12) := box27686_16_gram678_run32Rows.map Grid.ofRows
private theorem box27686_16_gram678_run32_eq : (box27686_16_gram678_run0.bind (run row27686Orientation.signs 23 0x52b6b284b573b2738273b781b4818471874142313210b398b198b794b1849174b19397838173217387a184718741)) = box27686_16_gram678_run32 := by decide +kernel

private theorem box27686_16_gram678_run : box27686_16_gram677_left.bind (run row27686Orientation.signs 55 0x52b6b284b573b2738273b781b4818471874142313210b398b198b794b1849174b19397838173217387a18471874198403210b398917484939783987381732173807387a1809184715371874197314031981032109174849397838473527391738173217387a14371703198403210) = box27686_16_gram678_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b284b573b2738273b781b4818471874142313210b398b198b794b1849174b19397838173217387a18471874198403210b398917484939783987381732173807387a1809184715371874197314031981032109174849397838473527391738173217387a14371703198403210 box27686_16_gram678_run0_eq (box27686_16_gram678_run32_eq)

def box27686_16_gram678 : Tree 12 := .close 55 0x52b6b284b573b2738273b781b4818471874142313210b398b198b794b1849174b19397838173217387a18471874198403210b398917484939783987381732173807387a1809184715371874197314031981032109174849397838473527391738173217387a14371703198403210
private theorem box27686_16_gram678_checked : box27686_16_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram677_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram678_run (by decide +kernel)

private def box27686_16_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram677_right.bind (run row27686Orientation.signs 32 0x71969176617591749783763287a196719731321063b996b8b39861a59174978381732173765387a18741a621862198402130321061a58493a2738273817321738073a653635287a184715371403198402130632032108473527381732173607287a175a1a371537143717031))).map Grid.toRows)
private def box27686_16_gram679_run0 : Option (Grid 12) := box27686_16_gram679_run0Rows.map Grid.ofRows
private theorem box27686_16_gram679_run0_eq : (box27686_16_gram677_right.bind (run row27686Orientation.signs 32 0x71969176617591749783763287a196719731321063b996b8b39861a59174978381732173765387a18741a621862198402130321061a58493a2738273817321738073a653635287a184715371403198402130632032108473527381732173607287a175a1a371537143717031)) = box27686_16_gram679_run0 := by decide +kernel

private def box27686_16_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram679_run0.bind (run row27686Orientation.signs 22 0x71969176617591749783763287a196719731321063b996b8b39861a59174978381732173765387a18741a621))).map Grid.toRows)
private def box27686_16_gram679_run32 : Option (Grid 12) := box27686_16_gram679_run32Rows.map Grid.ofRows
private theorem box27686_16_gram679_run32_eq : (box27686_16_gram679_run0.bind (run row27686Orientation.signs 22 0x71969176617591749783763287a196719731321063b996b8b39861a59174978381732173765387a18741a621)) = box27686_16_gram679_run32 := by decide +kernel

private theorem box27686_16_gram679_run : box27686_16_gram677_right.bind (run row27686Orientation.signs 54 0x71969176617591749783763287a196719731321063b996b8b39861a59174978381732173765387a18741a621862198402130321061a58493a2738273817321738073a653635287a184715371403198402130632032108473527381732173607287a175a1a371537143717031) = box27686_16_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x71969176617591749783763287a196719731321063b996b8b39861a59174978381732173765387a18741a621862198402130321061a58493a2738273817321738073a653635287a184715371403198402130632032108473527381732173607287a175a1a371537143717031 box27686_16_gram679_run0_eq (box27686_16_gram679_run32_eq)

def box27686_16_gram679 : Tree 12 := .close 54 0x71969176617591749783763287a196719731321063b996b8b39861a59174978381732173765387a18741a621862198402130321061a58493a2738273817321738073a653635287a184715371403198402130632032108473527381732173607287a175a1a371537143717031
private theorem box27686_16_gram679_checked : box27686_16_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram677_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram679_run (by decide +kernel)

def box27686_16_gram677 : Tree 12 := .split 27 0x21303210849397838473817387a1984021303210847381732173807387a1817387a1817387a1817387a184714031817387a143717031 1 7 (-56861732013596) box27686_16_gram678 box27686_16_gram679
private theorem box27686_16_gram677_checked : box27686_16_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram677_run box27686_16_gram677_left_eq box27686_16_gram677_right_eq box27686_16_gram678_checked box27686_16_gram679_checked

def box27686_16_gram673 : Tree 12 := .split 5 0x43a787a375a1a471a371 3 7 (27866141072741) box27686_16_gram674 box27686_16_gram677
private theorem box27686_16_gram673_checked : box27686_16_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram669_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram673_run box27686_16_gram673_left_eq box27686_16_gram673_right_eq box27686_16_gram674_checked box27686_16_gram677_checked

def box27686_16_gram669 : Tree 12 := .split 9 0x321021732130321021737032213032102173 1 10 (91492429629098) box27686_16_gram670 box27686_16_gram673
private theorem box27686_16_gram669_checked : box27686_16_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram668_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram669_run box27686_16_gram669_left_eq box27686_16_gram669_right_eq box27686_16_gram670_checked box27686_16_gram673_checked

private def box27686_16_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram668_right.bind (run row27686Orientation.signs 23 0x21303210217321303210217321303210217321303210217321303210217353712130321087a3217375a1a3714371))).map Grid.toRows)
private def box27686_16_gram680_run0 : Option (Grid 12) := box27686_16_gram680_run0Rows.map Grid.ofRows
private theorem box27686_16_gram680_run0_eq : (box27686_16_gram668_right.bind (run row27686Orientation.signs 23 0x21303210217321303210217321303210217321303210217321303210217353712130321087a3217375a1a3714371)) = box27686_16_gram680_run0 := by decide +kernel

private theorem box27686_16_gram680_run : box27686_16_gram668_right.bind (run row27686Orientation.signs 23 0x21303210217321303210217321303210217321303210217321303210217353712130321087a3217375a1a3714371) = box27686_16_gram680_run0 :=
  box27686_16_gram680_run0_eq

private def box27686_16_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram680_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram680_left : Option (Grid 12) := box27686_16_gram680_leftRows.map Grid.ofRows
private theorem box27686_16_gram680_left_eq : splitChild? row27686Orientation.signs box27686_16_gram680_run0 0 0 1 10 (91492429629098) false = box27686_16_gram680_left := by decide +kernel

private def box27686_16_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram680_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram680_right : Option (Grid 12) := box27686_16_gram680_rightRows.map Grid.ofRows
private theorem box27686_16_gram680_right_eq : splitChild? row27686Orientation.signs box27686_16_gram680_run0 0 0 1 10 (91492429629098) true = box27686_16_gram680_right := by decide +kernel

private def box27686_16_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram680_left.bind (run row27686Orientation.signs 32 0x21535362537175615261638761876175763287a16387762163a8618761a5817387a1a62186217621618761a58273817387a1a621762161a5817387a1a62161a5817387a1a6215273817376536352615287a1537152738173637287a175a1a371a2713210))).map Grid.toRows)
private def box27686_16_gram681_run0 : Option (Grid 12) := box27686_16_gram681_run0Rows.map Grid.ofRows
private theorem box27686_16_gram681_run0_eq : (box27686_16_gram680_left.bind (run row27686Orientation.signs 32 0x21535362537175615261638761876175763287a16387762163a8618761a5817387a1a62186217621618761a58273817387a1a621762161a5817387a1a62161a5817387a1a6215273817376536352615287a1537152738173637287a175a1a371a2713210)) = box27686_16_gram681_run0 := by decide +kernel

private def box27686_16_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram681_run0.bind (run row27686Orientation.signs 18 0x21535362537175615261638761876175763287a16387762163a8618761a5817387a1a621))).map Grid.toRows)
private def box27686_16_gram681_run32 : Option (Grid 12) := box27686_16_gram681_run32Rows.map Grid.ofRows
private theorem box27686_16_gram681_run32_eq : (box27686_16_gram681_run0.bind (run row27686Orientation.signs 18 0x21535362537175615261638761876175763287a16387762163a8618761a5817387a1a621)) = box27686_16_gram681_run32 := by decide +kernel

private theorem box27686_16_gram681_run : box27686_16_gram680_left.bind (run row27686Orientation.signs 50 0x21535362537175615261638761876175763287a16387762163a8618761a5817387a1a62186217621618761a58273817387a1a621762161a5817387a1a62161a5817387a1a6215273817376536352615287a1537152738173637287a175a1a371a2713210) = box27686_16_gram681_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21535362537175615261638761876175763287a16387762163a8618761a5817387a1a62186217621618761a58273817387a1a621762161a5817387a1a62161a5817387a1a6215273817376536352615287a1537152738173637287a175a1a371a2713210 box27686_16_gram681_run0_eq (box27686_16_gram681_run32_eq)

def box27686_16_gram681 : Tree 12 := .close 50 0x21535362537175615261638761876175763287a16387762163a8618761a5817387a1a62186217621618761a58273817387a1a621762161a5817387a1a62161a5817387a1a6215273817376536352615287a1537152738173637287a175a1a371a2713210
private theorem box27686_16_gram681_checked : box27686_16_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram680_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram681_run (by decide +kernel)

private def box27686_16_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram680_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a1817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a19541a2735273817387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_16_gram682_run0 : Option (Grid 12) := box27686_16_gram682_run0Rows.map Grid.ofRows
private theorem box27686_16_gram682_run0_eq : (box27686_16_gram680_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a1817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a19541a2735273817387a175a154a1a471a3713210)) = box27686_16_gram682_run0 := by decide +kernel

private def box27686_16_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram682_run0.bind (run row27686Orientation.signs 7 0x817387a1817387a1817387a18173))).map Grid.toRows)
private def box27686_16_gram682_run32 : Option (Grid 12) := box27686_16_gram682_run32Rows.map Grid.ofRows
private theorem box27686_16_gram682_run32_eq : (box27686_16_gram682_run0.bind (run row27686Orientation.signs 7 0x817387a1817387a1817387a18173)) = box27686_16_gram682_run32 := by decide +kernel

private theorem box27686_16_gram682_run : box27686_16_gram680_right.bind (run row27686Orientation.signs 39 0x817387a1817387a1817387a1817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a19541a2735273817387a175a154a1a471a3713210) = box27686_16_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x817387a1817387a1817387a1817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a19541a2735273817387a175a154a1a471a3713210 box27686_16_gram682_run0_eq (box27686_16_gram682_run32_eq)

private def box27686_16_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram682_run32 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram682_left : Option (Grid 12) := box27686_16_gram682_leftRows.map Grid.ofRows
private theorem box27686_16_gram682_left_eq : splitChild? row27686Orientation.signs box27686_16_gram682_run32 0 0 3 7 (27866141072741) false = box27686_16_gram682_left := by decide +kernel

private def box27686_16_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram682_run32 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram682_right : Option (Grid 12) := box27686_16_gram682_rightRows.map Grid.ofRows
private theorem box27686_16_gram682_right_eq : splitChild? row27686Orientation.signs box27686_16_gram682_run32 0 0 3 7 (27866141072741) true = box27686_16_gram682_right := by decide +kernel

private def box27686_16_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram682_left.bind (run row27686Orientation.signs 32 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a38287328432713287a175a1a68186718571a47184715471a3715371437142718261973142314031a6217621a0216021964095402130321043a7b58664a561a575a38573a273827381732173a073607276327132703287a175a18671a47164715471a371537143714031a62176216321602150212130321043a7a273817321736372713287a1a371))).map Grid.toRows)
private def box27686_16_gram683_run0 : Option (Grid 12) := box27686_16_gram683_run0Rows.map Grid.ofRows
private theorem box27686_16_gram683_run0_eq : (box27686_16_gram682_left.bind (run row27686Orientation.signs 32 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a38287328432713287a175a1a68186718571a47184715471a3715371437142718261973142314031a6217621a0216021964095402130321043a7b58664a561a575a38573a273827381732173a073607276327132703287a175a18671a47164715471a371537143714031a62176216321602150212130321043a7a273817321736372713287a1a371)) = box27686_16_gram683_run0 := by decide +kernel

private def box27686_16_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram683_run0.bind (run row27686Orientation.signs 32 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a38287328432713287a175a1a68186718571a47184715471a3715371437142718261973142314031a6217621a0216021964095402130321043a7b58664a561a575a38573a2738273))).map Grid.toRows)
private def box27686_16_gram683_run32 : Option (Grid 12) := box27686_16_gram683_run32Rows.map Grid.ofRows
private theorem box27686_16_gram683_run32_eq : (box27686_16_gram683_run0.bind (run row27686Orientation.signs 32 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a38287328432713287a175a1a68186718571a47184715471a3715371437142718261973142314031a6217621a0216021964095402130321043a7b58664a561a575a38573a2738273)) = box27686_16_gram683_run32 := by decide +kernel

private def box27686_16_gram683_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram683_run32.bind (run row27686Orientation.signs 32 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a382873284327132))).map Grid.toRows)
private def box27686_16_gram683_run64 : Option (Grid 12) := box27686_16_gram683_run64Rows.map Grid.ofRows
private theorem box27686_16_gram683_run64_eq : (box27686_16_gram683_run32.bind (run row27686Orientation.signs 32 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a382873284327132)) = box27686_16_gram683_run64 := by decide +kernel

private def box27686_16_gram683_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram683_run64.bind (run row27686Orientation.signs 29 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490))).map Grid.toRows)
private def box27686_16_gram683_run96 : Option (Grid 12) := box27686_16_gram683_run96Rows.map Grid.ofRows
private theorem box27686_16_gram683_run96_eq : (box27686_16_gram683_run64.bind (run row27686Orientation.signs 29 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490)) = box27686_16_gram683_run96 := by decide +kernel

private theorem box27686_16_gram683_run : box27686_16_gram682_left.bind (run row27686Orientation.signs 125 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a38287328432713287a175a1a68186718571a47184715471a3715371437142718261973142314031a6217621a0216021964095402130321043a7b58664a561a575a38573a273827381732173a073607276327132703287a175a18671a47164715471a371537143714031a62176216321602150212130321043a7a273817321736372713287a1a371) = box27686_16_gram683_run96 :=
  run_from_eq row27686Orientation.signs 32 93 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a38287328432713287a175a1a68186718571a47184715471a3715371437142718261973142314031a6217621a0216021964095402130321043a7b58664a561a575a38573a273827381732173a073607276327132703287a175a18671a47164715471a371537143714031a62176216321602150212130321043a7a273817321736372713287a1a371 box27686_16_gram683_run0_eq (run_from_eq row27686Orientation.signs 32 61 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a38287328432713287a175a1a68186718571a47184715471a3715371437142718261973142314031a6217621a0216021964095402130321043a7b58664a561a575a38573a2738273 box27686_16_gram683_run32_eq (run_from_eq row27686Orientation.signs 32 29 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a382873284327132 box27686_16_gram683_run64_eq (box27686_16_gram683_run96_eq)))

def box27686_16_gram683 : Tree 12 := .close 125 0x21b6b29661a56175967475a392a3b1939783b2839283a27382739143a382b3527632713287a1a6816481b28184715371437184618261a3216490a9409840964091402130321096b863b8b3a898b6ba86b58664a561a5b165a97475a3b193a2738273527381732173a0738073985395439143a38287328432713287a175a1a68186718571a47184715471a3715371437142718261973142314031a6217621a0216021964095402130321043a7b58664a561a575a38573a273827381732173a073607276327132703287a175a18671a47164715471a371537143714031a62176216321602150212130321043a7a273817321736372713287a1a371
private theorem box27686_16_gram683_checked : box27686_16_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram682_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram683_run (by decide +kernel)

private def box27686_16_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram682_right.bind (run row27686Orientation.signs 32 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261a621862161a5b165a273827381732173a382873287a18261a62121303210b58661a5a27381732173a382873287a185718261a6218621a27382738173a382873287a182612130321061a5a27381732173a382873287a18261a6212130321061a5a2738173217387a1a62186212130321082738173217387a1a273817387a1a371))).map Grid.toRows)
private def box27686_16_gram684_run0 : Option (Grid 12) := box27686_16_gram684_run0Rows.map Grid.ofRows
private theorem box27686_16_gram684_run0_eq : (box27686_16_gram682_right.bind (run row27686Orientation.signs 32 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261a621862161a5b165a273827381732173a382873287a18261a62121303210b58661a5a27381732173a382873287a185718261a6218621a27382738173a382873287a182612130321061a5a27381732173a382873287a18261a6212130321061a5a2738173217387a1a62186212130321082738173217387a1a273817387a1a371)) = box27686_16_gram684_run0 := by decide +kernel

private def box27686_16_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram684_run0.bind (run row27686Orientation.signs 32 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261a621862161a5b165a273827381732173a382873287a18261a62121303210b58661a5a27381732173a382873287a185718261a6218621a27382738173a3828732))).map Grid.toRows)
private def box27686_16_gram684_run32 : Option (Grid 12) := box27686_16_gram684_run32Rows.map Grid.ofRows
private theorem box27686_16_gram684_run32_eq : (box27686_16_gram684_run0.bind (run row27686Orientation.signs 32 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261a621862161a5b165a273827381732173a382873287a18261a62121303210b58661a5a27381732173a382873287a185718261a6218621a27382738173a3828732)) = box27686_16_gram684_run32 := by decide +kernel

private def box27686_16_gram684_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram684_run32.bind (run row27686Orientation.signs 15 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261))).map Grid.toRows)
private def box27686_16_gram684_run64 : Option (Grid 12) := box27686_16_gram684_run64Rows.map Grid.ofRows
private theorem box27686_16_gram684_run64_eq : (box27686_16_gram684_run32.bind (run row27686Orientation.signs 15 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261)) = box27686_16_gram684_run64 := by decide +kernel

private theorem box27686_16_gram684_run : box27686_16_gram682_right.bind (run row27686Orientation.signs 79 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261a621862161a5b165a273827381732173a382873287a18261a62121303210b58661a5a27381732173a382873287a185718261a6218621a27382738173a382873287a182612130321061a5a27381732173a382873287a18261a6212130321061a5a2738173217387a1a62186212130321082738173217387a1a273817387a1a371) = box27686_16_gram684_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261a621862161a5b165a273827381732173a382873287a18261a62121303210b58661a5a27381732173a382873287a185718261a6218621a27382738173a382873287a182612130321061a5a27381732173a382873287a18261a6212130321061a5a2738173217387a1a62186212130321082738173217387a1a273817387a1a371 box27686_16_gram684_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261a621862161a5b165a273827381732173a382873287a18261a62121303210b58661a5a27381732173a382873287a185718261a6218621a27382738173a3828732 box27686_16_gram684_run32_eq (box27686_16_gram684_run64_eq))

def box27686_16_gram684 : Tree 12 := .close 79 0x7632763163b8b3a661a5b381a6218621632163a8b1a6ba8661a5a6818261a621862161a5b165a273827381732173a382873287a18261a62121303210b58661a5a27381732173a382873287a185718261a6218621a27382738173a382873287a182612130321061a5a27381732173a382873287a18261a6212130321061a5a2738173217387a1a62186212130321082738173217387a1a273817387a1a371
private theorem box27686_16_gram684_checked : box27686_16_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram682_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram684_run (by decide +kernel)

def box27686_16_gram682 : Tree 12 := .split 39 0x817387a1817387a1817387a1817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a19541a2735273817387a175a154a1a471a3713210 3 7 (27866141072741) box27686_16_gram683 box27686_16_gram684
private theorem box27686_16_gram682_checked : box27686_16_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram680_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram682_run box27686_16_gram682_left_eq box27686_16_gram682_right_eq box27686_16_gram683_checked box27686_16_gram684_checked

def box27686_16_gram680 : Tree 12 := .split 23 0x21303210217321303210217321303210217321303210217321303210217353712130321087a3217375a1a3714371 1 10 (91492429629098) box27686_16_gram681 box27686_16_gram682
private theorem box27686_16_gram680_checked : box27686_16_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram668_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram680_run box27686_16_gram680_left_eq box27686_16_gram680_right_eq box27686_16_gram681_checked box27686_16_gram682_checked

def box27686_16_gram668 : Tree 12 := .split 4 0x3270a273a3717031 1 7 (-45318166141761) box27686_16_gram669 box27686_16_gram680
theorem box27686_16_gram668_checked : box27686_16_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram667_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram668_run box27686_16_gram668_left_eq box27686_16_gram668_right_eq box27686_16_gram669_checked box27686_16_gram680_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
