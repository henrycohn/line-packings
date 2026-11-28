module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box03.Bounds

/-! # Gram checks for row 22706 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram0_left.bind (run row22706Orientation.signs 10 0x5021213032102153213032102130321021533210))).map Grid.toRows)
private def box22706_3_gram1_run0 : Option (Grid 12) := box22706_3_gram1_run0Rows.map Grid.ofRows
private theorem box22706_3_gram1_run0_eq : (box22706_3_gram0_left.bind (run row22706Orientation.signs 10 0x5021213032102153213032102130321021533210)) = box22706_3_gram1_run0 := by decide +kernel

private theorem box22706_3_gram1_run : box22706_3_gram0_left.bind (run row22706Orientation.signs 10 0x5021213032102153213032102130321021533210) = box22706_3_gram1_run0 :=
  box22706_3_gram1_run0_eq

private def box22706_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram1_run0 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box22706_3_gram1_left : Option (Grid 12) := box22706_3_gram1_leftRows.map Grid.ofRows
private theorem box22706_3_gram1_left_eq : splitChild? row22706Orientation.signs box22706_3_gram1_run0 0 0 4 5 (67434296973385) false = box22706_3_gram1_left := by decide +kernel

private def box22706_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram1_run0 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box22706_3_gram1_right : Option (Grid 12) := box22706_3_gram1_rightRows.map Grid.ofRows
private theorem box22706_3_gram1_right_eq : splitChild? row22706Orientation.signs box22706_3_gram1_run0 0 0 4 5 (67434296973385) true = box22706_3_gram1_right := by decide +kernel

private def box22706_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram1_left.bind (run row22706Orientation.signs 32 0x406240316490439640966475637542756574756473647654605490a3425363527642753254a1a3415341403142a032a06490a94042a543957354a154605490a3a253956254a1a051a34132a06490a9409540a15492a390a3a25354a1a051a3415064a154435195416540))).map Grid.toRows)
private def box22706_3_gram2_run0 : Option (Grid 12) := box22706_3_gram2_run0Rows.map Grid.ofRows
private theorem box22706_3_gram2_run0_eq : (box22706_3_gram1_left.bind (run row22706Orientation.signs 32 0x406240316490439640966475637542756574756473647654605490a3425363527642753254a1a3415341403142a032a06490a94042a543957354a154605490a3a253956254a1a051a34132a06490a9409540a15492a390a3a25354a1a051a3415064a154435195416540)) = box22706_3_gram2_run0 := by decide +kernel

private def box22706_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram2_run0.bind (run row22706Orientation.signs 21 0x406240316490439640966475637542756574756473647654605490a3425363527642753254a1a3415341))).map Grid.toRows)
private def box22706_3_gram2_run32 : Option (Grid 12) := box22706_3_gram2_run32Rows.map Grid.ofRows
private theorem box22706_3_gram2_run32_eq : (box22706_3_gram2_run0.bind (run row22706Orientation.signs 21 0x406240316490439640966475637542756574756473647654605490a3425363527642753254a1a3415341)) = box22706_3_gram2_run32 := by decide +kernel

private theorem box22706_3_gram2_run : box22706_3_gram1_left.bind (run row22706Orientation.signs 53 0x406240316490439640966475637542756574756473647654605490a3425363527642753254a1a3415341403142a032a06490a94042a543957354a154605490a3a253956254a1a051a34132a06490a9409540a15492a390a3a25354a1a051a3415064a154435195416540) = box22706_3_gram2_run32 :=
  run_from_eq row22706Orientation.signs 32 21 0x406240316490439640966475637542756574756473647654605490a3425363527642753254a1a3415341403142a032a06490a94042a543957354a154605490a3a253956254a1a051a34132a06490a9409540a15492a390a3a25354a1a051a3415064a154435195416540 box22706_3_gram2_run0_eq (box22706_3_gram2_run32_eq)

def box22706_3_gram2 : Tree 12 := .close 53 0x406240316490439640966475637542756574756473647654605490a3425363527642753254a1a3415341403142a032a06490a94042a543957354a154605490a3a253956254a1a051a34132a06490a9409540a15492a390a3a25354a1a051a3415064a154435195416540
private theorem box22706_3_gram2_checked : box22706_3_gram2.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram2_run (by decide +kernel)

private def box22706_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154))).map Grid.toRows)
private def box22706_3_gram3_run0 : Option (Grid 12) := box22706_3_gram3_run0Rows.map Grid.ofRows
private theorem box22706_3_gram3_run0_eq : (box22706_3_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154)) = box22706_3_gram3_run0 := by decide +kernel

private theorem box22706_3_gram3_run : box22706_3_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154) = box22706_3_gram3_run0 :=
  box22706_3_gram3_run0_eq

private def box22706_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram3_run0 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box22706_3_gram3_left : Option (Grid 12) := box22706_3_gram3_leftRows.map Grid.ofRows
private theorem box22706_3_gram3_left_eq : splitChild? row22706Orientation.signs box22706_3_gram3_run0 0 0 0 5 (162140989275806) false = box22706_3_gram3_left := by decide +kernel

private def box22706_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram3_run0 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box22706_3_gram3_right : Option (Grid 12) := box22706_3_gram3_rightRows.map Grid.ofRows
private theorem box22706_3_gram3_right_eq : splitChild? row22706Orientation.signs box22706_3_gram3_run0 0 0 0 5 (162140989275806) true = box22706_3_gram3_right := by decide +kernel

private def box22706_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram3_left.bind (run row22706Orientation.signs 32 0xa0b6a674a7547654a054b0838053b3a26052753273514051a3415021649054602150a64065402130762053203210b2a6a395a974a7549754a154a7539753a253605276427532735143514251a05170514051a341a321502164909560546042602150a64095406540213053103210a253956260524351a0514051a3415021649021502130532032106052435180515021215065405310))).map Grid.toRows)
private def box22706_3_gram4_run0 : Option (Grid 12) := box22706_3_gram4_run0Rows.map Grid.ofRows
private theorem box22706_3_gram4_run0_eq : (box22706_3_gram3_left.bind (run row22706Orientation.signs 32 0xa0b6a674a7547654a054b0838053b3a26052753273514051a3415021649054602150a64065402130762053203210b2a6a395a974a7549754a154a7539753a253605276427532735143514251a05170514051a341a321502164909560546042602150a64095406540213053103210a253956260524351a0514051a3415021649021502130532032106052435180515021215065405310)) = box22706_3_gram4_run0 := by decide +kernel

private def box22706_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram4_run0.bind (run row22706Orientation.signs 32 0xa0b6a674a7547654a054b0838053b3a26052753273514051a3415021649054602150a64065402130762053203210b2a6a395a974a7549754a154a7539753a253605276427532735143514251a05170514051a341a321))).map Grid.toRows)
private def box22706_3_gram4_run32 : Option (Grid 12) := box22706_3_gram4_run32Rows.map Grid.ofRows
private theorem box22706_3_gram4_run32_eq : (box22706_3_gram4_run0.bind (run row22706Orientation.signs 32 0xa0b6a674a7547654a054b0838053b3a26052753273514051a3415021649054602150a64065402130762053203210b2a6a395a974a7549754a154a7539753a253605276427532735143514251a05170514051a341a321)) = box22706_3_gram4_run32 := by decide +kernel

private def box22706_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram4_run32.bind (run row22706Orientation.signs 11 0xa0b6a674a7547654a054b0838053b3a2605275327351))).map Grid.toRows)
private def box22706_3_gram4_run64 : Option (Grid 12) := box22706_3_gram4_run64Rows.map Grid.ofRows
private theorem box22706_3_gram4_run64_eq : (box22706_3_gram4_run32.bind (run row22706Orientation.signs 11 0xa0b6a674a7547654a054b0838053b3a2605275327351)) = box22706_3_gram4_run64 := by decide +kernel

private theorem box22706_3_gram4_run : box22706_3_gram3_left.bind (run row22706Orientation.signs 75 0xa0b6a674a7547654a054b0838053b3a26052753273514051a3415021649054602150a64065402130762053203210b2a6a395a974a7549754a154a7539753a253605276427532735143514251a05170514051a341a321502164909560546042602150a64095406540213053103210a253956260524351a0514051a3415021649021502130532032106052435180515021215065405310) = box22706_3_gram4_run64 :=
  run_from_eq row22706Orientation.signs 32 43 0xa0b6a674a7547654a054b0838053b3a26052753273514051a3415021649054602150a64065402130762053203210b2a6a395a974a7549754a154a7539753a253605276427532735143514251a05170514051a341a321502164909560546042602150a64095406540213053103210a253956260524351a0514051a3415021649021502130532032106052435180515021215065405310 box22706_3_gram4_run0_eq (run_from_eq row22706Orientation.signs 32 11 0xa0b6a674a7547654a054b0838053b3a26052753273514051a3415021649054602150a64065402130762053203210b2a6a395a974a7549754a154a7539753a253605276427532735143514251a05170514051a341a321 box22706_3_gram4_run32_eq (box22706_3_gram4_run64_eq))

def box22706_3_gram4 : Tree 12 := .close 75 0xa0b6a674a7547654a054b0838053b3a26052753273514051a3415021649054602150a64065402130762053203210b2a6a395a974a7549754a154a7539753a253605276427532735143514251a05170514051a341a321502164909560546042602150a64095406540213053103210a253956260524351a0514051a3415021649021502130532032106052435180515021215065405310
private theorem box22706_3_gram4_checked : box22706_3_gram4.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram4_run (by decide +kernel)

private theorem box22706_3_gram5_run : box22706_3_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_3_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_3_gram3_right

private def box22706_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram3_right 0 0 4 5 (90406185272195) false).map Grid.toRows)
private def box22706_3_gram5_left : Option (Grid 12) := box22706_3_gram5_leftRows.map Grid.ofRows
private theorem box22706_3_gram5_left_eq : splitChild? row22706Orientation.signs box22706_3_gram3_right 0 0 4 5 (90406185272195) false = box22706_3_gram5_left := by decide +kernel

private def box22706_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram3_right 0 0 4 5 (90406185272195) true).map Grid.toRows)
private def box22706_3_gram5_right : Option (Grid 12) := box22706_3_gram5_rightRows.map Grid.ofRows
private theorem box22706_3_gram5_right_eq : splitChild? row22706Orientation.signs box22706_3_gram3_right 0 0 4 5 (90406185272195) true = box22706_3_gram5_right := by decide +kernel

private def box22706_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram5_left.bind (run row22706Orientation.signs 4 0xa751a341a1544351))).map Grid.toRows)
private def box22706_3_gram6_run0 : Option (Grid 12) := box22706_3_gram6_run0Rows.map Grid.ofRows
private theorem box22706_3_gram6_run0_eq : (box22706_3_gram5_left.bind (run row22706Orientation.signs 4 0xa751a341a1544351)) = box22706_3_gram6_run0 := by decide +kernel

private theorem box22706_3_gram6_run : box22706_3_gram5_left.bind (run row22706Orientation.signs 4 0xa751a341a1544351) = box22706_3_gram6_run0 :=
  box22706_3_gram6_run0_eq

private def box22706_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram6_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22706_3_gram6_left : Option (Grid 12) := box22706_3_gram6_leftRows.map Grid.ofRows
private theorem box22706_3_gram6_left_eq : splitChild? row22706Orientation.signs box22706_3_gram6_run0 0 0 0 5 (183703308021025) false = box22706_3_gram6_left := by decide +kernel

private def box22706_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram6_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22706_3_gram6_right : Option (Grid 12) := box22706_3_gram6_rightRows.map Grid.ofRows
private theorem box22706_3_gram6_right_eq : splitChild? row22706Orientation.signs box22706_3_gram6_run0 0 0 0 5 (183703308021025) true = box22706_3_gram6_right := by decide +kernel

private def box22706_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram6_left.bind (run row22706Orientation.signs 32 0xb485847585b4b584b564b4a06490b46065408430a0b6b4a5b583b083b5a2b3a2b0627532a3414031a6403210b2a643958475a2539562a34192a06490a940a64021303210a2536052a35173514351a0518051405185313250215065405310))).map Grid.toRows)
private def box22706_3_gram7_run0 : Option (Grid 12) := box22706_3_gram7_run0Rows.map Grid.ofRows
private theorem box22706_3_gram7_run0_eq : (box22706_3_gram6_left.bind (run row22706Orientation.signs 32 0xb485847585b4b584b564b4a06490b46065408430a0b6b4a5b583b083b5a2b3a2b0627532a3414031a6403210b2a643958475a2539562a34192a06490a940a64021303210a2536052a35173514351a0518051405185313250215065405310)) = box22706_3_gram7_run0 := by decide +kernel

private def box22706_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram7_run0.bind (run row22706Orientation.signs 15 0xb485847585b4b584b564b4a06490b46065408430a0b6b4a5b583b083b5a2))).map Grid.toRows)
private def box22706_3_gram7_run32 : Option (Grid 12) := box22706_3_gram7_run32Rows.map Grid.ofRows
private theorem box22706_3_gram7_run32_eq : (box22706_3_gram7_run0.bind (run row22706Orientation.signs 15 0xb485847585b4b584b564b4a06490b46065408430a0b6b4a5b583b083b5a2)) = box22706_3_gram7_run32 := by decide +kernel

private theorem box22706_3_gram7_run : box22706_3_gram6_left.bind (run row22706Orientation.signs 47 0xb485847585b4b584b564b4a06490b46065408430a0b6b4a5b583b083b5a2b3a2b0627532a3414031a6403210b2a643958475a2539562a34192a06490a940a64021303210a2536052a35173514351a0518051405185313250215065405310) = box22706_3_gram7_run32 :=
  run_from_eq row22706Orientation.signs 32 15 0xb485847585b4b584b564b4a06490b46065408430a0b6b4a5b583b083b5a2b3a2b0627532a3414031a6403210b2a643958475a2539562a34192a06490a940a64021303210a2536052a35173514351a0518051405185313250215065405310 box22706_3_gram7_run0_eq (box22706_3_gram7_run32_eq)

def box22706_3_gram7 : Tree 12 := .close 47 0xb485847585b4b584b564b4a06490b46065408430a0b6b4a5b583b083b5a2b3a2b0627532a3414031a6403210b2a643958475a2539562a34192a06490a940a64021303210a2536052a35173514351a0518051405185313250215065405310
private theorem box22706_3_gram7_checked : box22706_3_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram7_run (by decide +kernel)

private def box22706_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram6_right.bind (run row22706Orientation.signs 16 0x956292a06490321092a3a253215332102153a940a351a0514051215065405310))).map Grid.toRows)
private def box22706_3_gram8_run0 : Option (Grid 12) := box22706_3_gram8_run0Rows.map Grid.ofRows
private theorem box22706_3_gram8_run0_eq : (box22706_3_gram6_right.bind (run row22706Orientation.signs 16 0x956292a06490321092a3a253215332102153a940a351a0514051215065405310)) = box22706_3_gram8_run0 := by decide +kernel

private theorem box22706_3_gram8_run : box22706_3_gram6_right.bind (run row22706Orientation.signs 16 0x956292a06490321092a3a253215332102153a940a351a0514051215065405310) = box22706_3_gram8_run0 :=
  box22706_3_gram8_run0_eq

private def box22706_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram8_run0 0 0 4 5 (78920241122790) false).map Grid.toRows)
private def box22706_3_gram8_left : Option (Grid 12) := box22706_3_gram8_leftRows.map Grid.ofRows
private theorem box22706_3_gram8_left_eq : splitChild? row22706Orientation.signs box22706_3_gram8_run0 0 0 4 5 (78920241122790) false = box22706_3_gram8_left := by decide +kernel

private def box22706_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram8_run0 0 0 4 5 (78920241122790) true).map Grid.toRows)
private def box22706_3_gram8_right : Option (Grid 12) := box22706_3_gram8_rightRows.map Grid.ofRows
private theorem box22706_3_gram8_right_eq : splitChild? row22706Orientation.signs box22706_3_gram8_run0 0 0 4 5 (78920241122790) true = box22706_3_gram8_right := by decide +kernel

private def box22706_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram8_left.bind (run row22706Orientation.signs 32 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a390a36193b083a25342539143b9a2b3a2b1a2807260527642a341534140316490a940654082bab296439570a4a75492a390a3a25342532153b9a295626052a8327532a341403192a032a0a9406540b2a64395735492a390a3a253956260528271a051a34192a06490a940a6406540439571a4a754a154a0546052435140516540))).map Grid.toRows)
private def box22706_3_gram9_run0 : Option (Grid 12) := box22706_3_gram9_run0Rows.map Grid.ofRows
private theorem box22706_3_gram9_run0_eq : (box22706_3_gram8_left.bind (run row22706Orientation.signs 32 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a390a36193b083a25342539143b9a2b3a2b1a2807260527642a341534140316490a940654082bab296439570a4a75492a390a3a25342532153b9a295626052a8327532a341403192a032a0a9406540b2a64395735492a390a3a253956260528271a051a34192a06490a940a6406540439571a4a754a154a0546052435140516540)) = box22706_3_gram9_run0 := by decide +kernel

private def box22706_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram9_run0.bind (run row22706Orientation.signs 32 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a390a36193b083a25342539143b9a2b3a2b1a2807260527642a341534140316490a940654082bab296439570a4a75492a390a3a25342532153b9a295626052a832))).map Grid.toRows)
private def box22706_3_gram9_run32 : Option (Grid 12) := box22706_3_gram9_run32Rows.map Grid.ofRows
private theorem box22706_3_gram9_run32_eq : (box22706_3_gram9_run0.bind (run row22706Orientation.signs 32 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a390a36193b083a25342539143b9a2b3a2b1a2807260527642a341534140316490a940654082bab296439570a4a75492a390a3a25342532153b9a295626052a832)) = box22706_3_gram9_run32 := by decide +kernel

private def box22706_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram9_run32.bind (run row22706Orientation.signs 19 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a3))).map Grid.toRows)
private def box22706_3_gram9_run64 : Option (Grid 12) := box22706_3_gram9_run64Rows.map Grid.ofRows
private theorem box22706_3_gram9_run64_eq : (box22706_3_gram9_run32.bind (run row22706Orientation.signs 19 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a3)) = box22706_3_gram9_run64 := by decide +kernel

private theorem box22706_3_gram9_run : box22706_3_gram8_left.bind (run row22706Orientation.signs 83 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a390a36193b083a25342539143b9a2b3a2b1a2807260527642a341534140316490a940654082bab296439570a4a75492a390a3a25342532153b9a295626052a8327532a341403192a032a0a9406540b2a64395735492a390a3a253956260528271a051a34192a06490a940a6406540439571a4a754a154a0546052435140516540) = box22706_3_gram9_run64 :=
  run_from_eq row22706Orientation.signs 32 51 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a390a36193b083a25342539143b9a2b3a2b1a2807260527642a341534140316490a940654082bab296439570a4a75492a390a3a25342532153b9a295626052a8327532a341403192a032a0a9406540b2a64395735492a390a3a253956260528271a051a34192a06490a940a6406540439571a4a754a154a0546052435140516540 box22706_3_gram9_run0_eq (run_from_eq row22706Orientation.signs 32 19 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a390a36193b083a25342539143b9a2b3a2b1a2807260527642a341534140316490a940654082bab296439570a4a75492a390a3a25342532153b9a295626052a832 box22706_3_gram9_run32_eq (box22706_3_gram9_run64_eq))

def box22706_3_gram9 : Tree 12 := .close 83 0xb27575b4b574b564b4727532b781b761b4a032a0b4906490b460b296617576547354615492a390a36193b083a25342539143b9a2b3a2b1a2807260527642a341534140316490a940654082bab296439570a4a75492a390a3a25342532153b9a295626052a8327532a341403192a032a0a9406540b2a64395735492a390a3a253956260528271a051a34192a06490a940a6406540439571a4a754a154a0546052435140516540
private theorem box22706_3_gram9_checked : box22706_3_gram9.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram9_run (by decide +kernel)

private def box22706_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram8_right.bind (run row22706Orientation.signs 32 0x21b8b187b296b7a4b1a2b9a0b46082bab296b083b9a2b3a2b0a28072b06282bab296b9a2a83292a032a0a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051))).map Grid.toRows)
private def box22706_3_gram10_run0 : Option (Grid 12) := box22706_3_gram10_run0Rows.map Grid.ofRows
private theorem box22706_3_gram10_run0_eq : (box22706_3_gram8_right.bind (run row22706Orientation.signs 32 0x21b8b187b296b7a4b1a2b9a0b46082bab296b083b9a2b3a2b0a28072b06282bab296b9a2a83292a032a0a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051)) = box22706_3_gram10_run0 := by decide +kernel

private def box22706_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram10_run0.bind (run row22706Orientation.signs 4 0x21b8b187b296b7a4))).map Grid.toRows)
private def box22706_3_gram10_run32 : Option (Grid 12) := box22706_3_gram10_run32Rows.map Grid.ofRows
private theorem box22706_3_gram10_run32_eq : (box22706_3_gram10_run0.bind (run row22706Orientation.signs 4 0x21b8b187b296b7a4)) = box22706_3_gram10_run32 := by decide +kernel

private theorem box22706_3_gram10_run : box22706_3_gram8_right.bind (run row22706Orientation.signs 36 0x21b8b187b296b7a4b1a2b9a0b46082bab296b083b9a2b3a2b0a28072b06282bab296b9a2a83292a032a0a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051) = box22706_3_gram10_run32 :=
  run_from_eq row22706Orientation.signs 32 4 0x21b8b187b296b7a4b1a2b9a0b46082bab296b083b9a2b3a2b0a28072b06282bab296b9a2a83292a032a0a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051 box22706_3_gram10_run0_eq (box22706_3_gram10_run32_eq)

def box22706_3_gram10 : Tree 12 := .close 36 0x21b8b187b296b7a4b1a2b9a0b46082bab296b083b9a2b3a2b0a28072b06282bab296b9a2a83292a032a0a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051
private theorem box22706_3_gram10_checked : box22706_3_gram10.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box22706_3_gram10_run (by decide +kernel)

def box22706_3_gram8 : Tree 12 := .split 16 0x956292a06490321092a3a253215332102153a940a351a0514051215065405310 4 5 (78920241122790) box22706_3_gram9 box22706_3_gram10
private theorem box22706_3_gram8_checked : box22706_3_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram8_run box22706_3_gram8_left_eq box22706_3_gram8_right_eq box22706_3_gram9_checked box22706_3_gram10_checked

def box22706_3_gram6 : Tree 12 := .split 4 0xa751a341a1544351 0 5 (183703308021025) box22706_3_gram7 box22706_3_gram8
private theorem box22706_3_gram6_checked : box22706_3_gram6.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box22706_3_gram6_run box22706_3_gram6_left_eq box22706_3_gram6_right_eq box22706_3_gram7_checked box22706_3_gram8_checked

private def box22706_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram5_right.bind (run row22706Orientation.signs 5 0xa751a3416490a1544051))).map Grid.toRows)
private def box22706_3_gram11_run0 : Option (Grid 12) := box22706_3_gram11_run0Rows.map Grid.ofRows
private theorem box22706_3_gram11_run0_eq : (box22706_3_gram5_right.bind (run row22706Orientation.signs 5 0xa751a3416490a1544051)) = box22706_3_gram11_run0 := by decide +kernel

private theorem box22706_3_gram11_run : box22706_3_gram5_right.bind (run row22706Orientation.signs 5 0xa751a3416490a1544051) = box22706_3_gram11_run0 :=
  box22706_3_gram11_run0_eq

private def box22706_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram11_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22706_3_gram11_left : Option (Grid 12) := box22706_3_gram11_leftRows.map Grid.ofRows
private theorem box22706_3_gram11_left_eq : splitChild? row22706Orientation.signs box22706_3_gram11_run0 0 0 0 5 (183703308021025) false = box22706_3_gram11_left := by decide +kernel

private def box22706_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram11_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22706_3_gram11_right : Option (Grid 12) := box22706_3_gram11_rightRows.map Grid.ofRows
private theorem box22706_3_gram11_right_eq : splitChild? row22706Orientation.signs box22706_3_gram11_run0 0 0 0 5 (183703308021025) true = box22706_3_gram11_right := by decide +kernel

private def box22706_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram11_left.bind (run row22706Orientation.signs 32 0xb38585b4b5a4b4a0b460b083b3a2b062a321649021303210b2a6a25321536052a341a6406540843021303210847560524351a051805140518531215065405310))).map Grid.toRows)
private def box22706_3_gram12_run0 : Option (Grid 12) := box22706_3_gram12_run0Rows.map Grid.ofRows
private theorem box22706_3_gram12_run0_eq : (box22706_3_gram11_left.bind (run row22706Orientation.signs 32 0xb38585b4b5a4b4a0b460b083b3a2b062a321649021303210b2a6a25321536052a341a6406540843021303210847560524351a051805140518531215065405310)) = box22706_3_gram12_run0 := by decide +kernel

private theorem box22706_3_gram12_run : box22706_3_gram11_left.bind (run row22706Orientation.signs 32 0xb38585b4b5a4b4a0b460b083b3a2b062a321649021303210b2a6a25321536052a341a6406540843021303210847560524351a051805140518531215065405310) = box22706_3_gram12_run0 :=
  box22706_3_gram12_run0_eq

def box22706_3_gram12 : Tree 12 := .close 32 0xb38585b4b5a4b4a0b460b083b3a2b062a321649021303210b2a6a25321536052a341a6406540843021303210847560524351a051805140518531215065405310
private theorem box22706_3_gram12_checked : box22706_3_gram12.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram12_run (by decide +kernel)

private def box22706_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram11_right.bind (run row22706Orientation.signs 20 0x3210a2532153b062321021533210b2a6a2532153a640321021538271a351a0514051a32121505310))).map Grid.toRows)
private def box22706_3_gram13_run0 : Option (Grid 12) := box22706_3_gram13_run0Rows.map Grid.ofRows
private theorem box22706_3_gram13_run0_eq : (box22706_3_gram11_right.bind (run row22706Orientation.signs 20 0x3210a2532153b062321021533210b2a6a2532153a640321021538271a351a0514051a32121505310)) = box22706_3_gram13_run0 := by decide +kernel

private theorem box22706_3_gram13_run : box22706_3_gram11_right.bind (run row22706Orientation.signs 20 0x3210a2532153b062321021533210b2a6a2532153a640321021538271a351a0514051a32121505310) = box22706_3_gram13_run0 :=
  box22706_3_gram13_run0_eq

private def box22706_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram13_run0 0 0 4 5 (101892129421600) false).map Grid.toRows)
private def box22706_3_gram13_left : Option (Grid 12) := box22706_3_gram13_leftRows.map Grid.ofRows
private theorem box22706_3_gram13_left_eq : splitChild? row22706Orientation.signs box22706_3_gram13_run0 0 0 4 5 (101892129421600) false = box22706_3_gram13_left := by decide +kernel

private def box22706_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram13_run0 0 0 4 5 (101892129421600) true).map Grid.toRows)
private def box22706_3_gram13_right : Option (Grid 12) := box22706_3_gram13_rightRows.map Grid.ofRows
private theorem box22706_3_gram13_right_eq : splitChild? row22706Orientation.signs box22706_3_gram13_run0 0 0 4 5 (101892129421600) true = box22706_3_gram13_right := by decide +kernel

private def box22706_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram13_left.bind (run row22706Orientation.signs 32 0x21b8b187b296b1a5b7a4b5a4b9a0b460b064b054b083b3a2b4a0b296b4a58064b583b083b9a2b5a2b3a292a0a940843086bab2a6a2538072a87185718271a051a341a821a64071a470a4a754a154a05443514051))).map Grid.toRows)
private def box22706_3_gram14_run0 : Option (Grid 12) := box22706_3_gram14_run0Rows.map Grid.ofRows
private theorem box22706_3_gram14_run0_eq : (box22706_3_gram13_left.bind (run row22706Orientation.signs 32 0x21b8b187b296b1a5b7a4b5a4b9a0b460b064b054b083b3a2b4a0b296b4a58064b583b083b9a2b5a2b3a292a0a940843086bab2a6a2538072a87185718271a051a341a821a64071a470a4a754a154a05443514051)) = box22706_3_gram14_run0 := by decide +kernel

private def box22706_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram14_run0.bind (run row22706Orientation.signs 10 0x21b8b187b296b1a5b7a4b5a4b9a0b460b064b054))).map Grid.toRows)
private def box22706_3_gram14_run32 : Option (Grid 12) := box22706_3_gram14_run32Rows.map Grid.ofRows
private theorem box22706_3_gram14_run32_eq : (box22706_3_gram14_run0.bind (run row22706Orientation.signs 10 0x21b8b187b296b1a5b7a4b5a4b9a0b460b064b054)) = box22706_3_gram14_run32 := by decide +kernel

private theorem box22706_3_gram14_run : box22706_3_gram13_left.bind (run row22706Orientation.signs 42 0x21b8b187b296b1a5b7a4b5a4b9a0b460b064b054b083b3a2b4a0b296b4a58064b583b083b9a2b5a2b3a292a0a940843086bab2a6a2538072a87185718271a051a341a821a64071a470a4a754a154a05443514051) = box22706_3_gram14_run32 :=
  run_from_eq row22706Orientation.signs 32 10 0x21b8b187b296b1a5b7a4b5a4b9a0b460b064b054b083b3a2b4a0b296b4a58064b583b083b9a2b5a2b3a292a0a940843086bab2a6a2538072a87185718271a051a341a821a64071a470a4a754a154a05443514051 box22706_3_gram14_run0_eq (box22706_3_gram14_run32_eq)

def box22706_3_gram14 : Tree 12 := .close 42 0x21b8b187b296b1a5b7a4b5a4b9a0b460b064b054b083b3a2b4a0b296b4a58064b583b083b9a2b5a2b3a292a0a940843086bab2a6a2538072a87185718271a051a341a821a64071a470a4a754a154a05443514051
private theorem box22706_3_gram14_checked : box22706_3_gram14.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram14_run (by decide +kernel)

private def box22706_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram13_right.bind (run row22706Orientation.signs 32 0xb754b5a2b472b5627562764276b1b781b281b4a0b460b130a2b6b296b1a4b064b283b083b3a2b9a0b4a0b460a2b6b29661a58064b283b083b043b3a28072b9a092a0a940a640843086bab2a670a4b083a253b3a28072a8718271a351a051a821a640654071a470a4a754a154a054425343514051))).map Grid.toRows)
private def box22706_3_gram15_run0 : Option (Grid 12) := box22706_3_gram15_run0Rows.map Grid.ofRows
private theorem box22706_3_gram15_run0_eq : (box22706_3_gram13_right.bind (run row22706Orientation.signs 32 0xb754b5a2b472b5627562764276b1b781b281b4a0b460b130a2b6b296b1a4b064b283b083b3a2b9a0b4a0b460a2b6b29661a58064b283b083b043b3a28072b9a092a0a940a640843086bab2a670a4b083a253b3a28072a8718271a351a051a821a640654071a470a4a754a154a054425343514051)) = box22706_3_gram15_run0 := by decide +kernel

private def box22706_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram15_run0.bind (run row22706Orientation.signs 26 0xb754b5a2b472b5627562764276b1b781b281b4a0b460b130a2b6b296b1a4b064b283b083b3a2b9a0b4a0b460a2b6b29661a58064))).map Grid.toRows)
private def box22706_3_gram15_run32 : Option (Grid 12) := box22706_3_gram15_run32Rows.map Grid.ofRows
private theorem box22706_3_gram15_run32_eq : (box22706_3_gram15_run0.bind (run row22706Orientation.signs 26 0xb754b5a2b472b5627562764276b1b781b281b4a0b460b130a2b6b296b1a4b064b283b083b3a2b9a0b4a0b460a2b6b29661a58064)) = box22706_3_gram15_run32 := by decide +kernel

private theorem box22706_3_gram15_run : box22706_3_gram13_right.bind (run row22706Orientation.signs 58 0xb754b5a2b472b5627562764276b1b781b281b4a0b460b130a2b6b296b1a4b064b283b083b3a2b9a0b4a0b460a2b6b29661a58064b283b083b043b3a28072b9a092a0a940a640843086bab2a670a4b083a253b3a28072a8718271a351a051a821a640654071a470a4a754a154a054425343514051) = box22706_3_gram15_run32 :=
  run_from_eq row22706Orientation.signs 32 26 0xb754b5a2b472b5627562764276b1b781b281b4a0b460b130a2b6b296b1a4b064b283b083b3a2b9a0b4a0b460a2b6b29661a58064b283b083b043b3a28072b9a092a0a940a640843086bab2a670a4b083a253b3a28072a8718271a351a051a821a640654071a470a4a754a154a054425343514051 box22706_3_gram15_run0_eq (box22706_3_gram15_run32_eq)

def box22706_3_gram15 : Tree 12 := .close 58 0xb754b5a2b472b5627562764276b1b781b281b4a0b460b130a2b6b296b1a4b064b283b083b3a2b9a0b4a0b460a2b6b29661a58064b283b083b043b3a28072b9a092a0a940a640843086bab2a670a4b083a253b3a28072a8718271a351a051a821a640654071a470a4a754a154a054425343514051
private theorem box22706_3_gram15_checked : box22706_3_gram15.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box22706_3_gram15_run (by decide +kernel)

def box22706_3_gram13 : Tree 12 := .split 20 0x3210a2532153b062321021533210b2a6a2532153a640321021538271a351a0514051a32121505310 4 5 (101892129421600) box22706_3_gram14 box22706_3_gram15
private theorem box22706_3_gram13_checked : box22706_3_gram13.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram13_run box22706_3_gram13_left_eq box22706_3_gram13_right_eq box22706_3_gram14_checked box22706_3_gram15_checked

def box22706_3_gram11 : Tree 12 := .split 5 0xa751a3416490a1544051 0 5 (183703308021025) box22706_3_gram12 box22706_3_gram13
private theorem box22706_3_gram11_checked : box22706_3_gram11.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram11_run box22706_3_gram11_left_eq box22706_3_gram11_right_eq box22706_3_gram12_checked box22706_3_gram13_checked

def box22706_3_gram5 : Tree 12 := .split 0 0x0 4 5 (90406185272195) box22706_3_gram6 box22706_3_gram11
private theorem box22706_3_gram5_checked : box22706_3_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram5_run box22706_3_gram5_left_eq box22706_3_gram5_right_eq box22706_3_gram6_checked box22706_3_gram11_checked

def box22706_3_gram3 : Tree 12 := .split 2 0xa251a154 0 5 (162140989275806) box22706_3_gram4 box22706_3_gram5
private theorem box22706_3_gram3_checked : box22706_3_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram3_run box22706_3_gram3_left_eq box22706_3_gram3_right_eq box22706_3_gram4_checked box22706_3_gram5_checked

def box22706_3_gram1 : Tree 12 := .split 10 0x5021213032102153213032102130321021533210 4 5 (67434296973385) box22706_3_gram2 box22706_3_gram3
theorem box22706_3_gram1_checked : box22706_3_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_3_gram1_run box22706_3_gram1_left_eq box22706_3_gram1_right_eq box22706_3_gram2_checked box22706_3_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
