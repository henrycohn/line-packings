module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.Bounds

/-! # Gram checks for row 20987 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_11_gram20_run : box20987_11_gram19_left.bind (run row20987Orientation.signs 0 0x0) = box20987_11_gram19_left :=
  run_from_zero row20987Orientation.signs 0 box20987_11_gram19_left

private def box20987_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram19_left 0 0 0 7 (104899333702129) false).map Grid.toRows)
private def box20987_11_gram20_left : Option (Grid 12) := box20987_11_gram20_leftRows.map Grid.ofRows
private theorem box20987_11_gram20_left_eq : splitChild? row20987Orientation.signs box20987_11_gram19_left 0 0 0 7 (104899333702129) false = box20987_11_gram20_left := by decide +kernel

private def box20987_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram19_left 0 0 0 7 (104899333702129) true).map Grid.toRows)
private def box20987_11_gram20_right : Option (Grid 12) := box20987_11_gram20_rightRows.map Grid.ofRows
private theorem box20987_11_gram20_right_eq : splitChild? row20987Orientation.signs box20987_11_gram19_left 0 0 0 7 (104899333702129) true = box20987_11_gram20_right := by decide +kernel

private def box20987_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram20_left.bind (run row20987Orientation.signs 32 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b38073846363726072605294b19871b4705470b37032707640b540b3406340b140714093b797b591b5b4759475917590b4b5746574507473547154705487b360529451b4705470b3707640b5407540b340b1407140657450747354705465436052534150416570b470547076407540b430b130547150717541b370734071407130))).map Grid.toRows)
private def box20987_11_gram21_run0 : Option (Grid 12) := box20987_11_gram21_run0Rows.map Grid.ofRows
private theorem box20987_11_gram21_run0_eq : (box20987_11_gram20_left.bind (run row20987Orientation.signs 32 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b38073846363726072605294b19871b4705470b37032707640b540b3406340b140714093b797b591b5b4759475917590b4b5746574507473547154705487b360529451b4705470b3707640b5407540b340b1407140657450747354705465436052534150416570b470547076407540b430b130547150717541b370734071407130)) = box20987_11_gram21_run0 := by decide +kernel

private def box20987_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram21_run0.bind (run row20987Orientation.signs 32 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b38073846363726072605294b19871b4705470b37032707640b540b3406340b140714093b797b591b5b4759475917590b4b5746574507473547154705487b36052))).map Grid.toRows)
private def box20987_11_gram21_run32 : Option (Grid 12) := box20987_11_gram21_run32Rows.map Grid.ofRows
private theorem box20987_11_gram21_run32_eq : (box20987_11_gram21_run0.bind (run row20987Orientation.signs 32 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b38073846363726072605294b19871b4705470b37032707640b540b3406340b140714093b797b591b5b4759475917590b4b5746574507473547154705487b36052)) = box20987_11_gram21_run32 := by decide +kernel

private def box20987_11_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram21_run32.bind (run row20987Orientation.signs 30 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b3))).map Grid.toRows)
private def box20987_11_gram21_run64 : Option (Grid 12) := box20987_11_gram21_run64Rows.map Grid.ofRows
private theorem box20987_11_gram21_run64_eq : (box20987_11_gram21_run32.bind (run row20987Orientation.signs 30 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b3)) = box20987_11_gram21_run64 := by decide +kernel

private theorem box20987_11_gram21_run : box20987_11_gram20_left.bind (run row20987Orientation.signs 94 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b38073846363726072605294b19871b4705470b37032707640b540b3406340b140714093b797b591b5b4759475917590b4b5746574507473547154705487b360529451b4705470b3707640b5407540b340b1407140657450747354705465436052534150416570b470547076407540b430b130547150717541b370734071407130) = box20987_11_gram21_run64 :=
  run_from_eq row20987Orientation.signs 32 62 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b38073846363726072605294b19871b4705470b37032707640b540b3406340b140714093b797b591b5b4759475917590b4b5746574507473547154705487b360529451b4705470b3707640b5407540b340b1407140657450747354705465436052534150416570b470547076407540b430b130547150717541b370734071407130 box20987_11_gram21_run0_eq (run_from_eq row20987Orientation.signs 32 30 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b38073846363726072605294b19871b4705470b37032707640b540b3406340b140714093b797b591b5b4759475917590b4b5746574507473547154705487b36052 box20987_11_gram21_run32_eq (box20987_11_gram21_run64_eq))

def box20987_11_gram21 : Tree 12 := .close 94 0xb593b583b370b54085b993b8b57473649854857384539871537187b094b0b47054707640b5406340714085b9947593759075b57473649054705480b38073846363726072605294b19871b4705470b37032707640b540b3406340b140714093b797b591b5b4759475917590b4b5746574507473547154705487b360529451b4705470b3707640b5407540b340b1407140657450747354705465436052534150416570b470547076407540b430b130547150717541b370734071407130
private theorem box20987_11_gram21_checked : box20987_11_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_11_gram21_run (by decide +kernel)

private theorem box20987_11_gram22_run : box20987_11_gram20_right.bind (run row20987Orientation.signs 0 0x0) = box20987_11_gram20_right :=
  run_from_zero row20987Orientation.signs 0 box20987_11_gram20_right

private def box20987_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram20_right 0 0 0 11 (87261221579005) false).map Grid.toRows)
private def box20987_11_gram22_left : Option (Grid 12) := box20987_11_gram22_leftRows.map Grid.ofRows
private theorem box20987_11_gram22_left_eq : splitChild? row20987Orientation.signs box20987_11_gram20_right 0 0 0 11 (87261221579005) false = box20987_11_gram22_left := by decide +kernel

private def box20987_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram20_right 0 0 0 11 (87261221579005) true).map Grid.toRows)
private def box20987_11_gram22_right : Option (Grid 12) := box20987_11_gram22_rightRows.map Grid.ofRows
private theorem box20987_11_gram22_right_eq : splitChild? row20987Orientation.signs box20987_11_gram20_right 0 0 0 11 (87261221579005) true = box20987_11_gram22_right := by decide +kernel

private def box20987_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b270b130703232b0b370b270))).map Grid.toRows)
private def box20987_11_gram23_run0 : Option (Grid 12) := box20987_11_gram23_run0Rows.map Grid.ofRows
private theorem box20987_11_gram23_run0_eq : (box20987_11_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b270b130703232b0b370b270)) = box20987_11_gram23_run0 := by decide +kernel

private theorem box20987_11_gram23_run : box20987_11_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b270b130703232b0b370b270) = box20987_11_gram23_run0 :=
  box20987_11_gram23_run0_eq

private def box20987_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram23_run0 0 0 0 7 (115628975468641) false).map Grid.toRows)
private def box20987_11_gram23_left : Option (Grid 12) := box20987_11_gram23_leftRows.map Grid.ofRows
private theorem box20987_11_gram23_left_eq : splitChild? row20987Orientation.signs box20987_11_gram23_run0 0 0 0 7 (115628975468641) false = box20987_11_gram23_left := by decide +kernel

private def box20987_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram23_run0 0 0 0 7 (115628975468641) true).map Grid.toRows)
private def box20987_11_gram23_right : Option (Grid 12) := box20987_11_gram23_rightRows.map Grid.ofRows
private theorem box20987_11_gram23_right_eq : splitChild? row20987Orientation.signs box20987_11_gram23_run0 0 0 0 7 (115628975468641) true = box20987_11_gram23_right := by decide +kernel

private def box20987_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram23_left.bind (run row20987Orientation.signs 21 0x53b993b8937597b39871937193b797b591b5917587b3b573b5327532537132b0b370b270734071407130))).map Grid.toRows)
private def box20987_11_gram24_run0 : Option (Grid 12) := box20987_11_gram24_run0Rows.map Grid.ofRows
private theorem box20987_11_gram24_run0_eq : (box20987_11_gram23_left.bind (run row20987Orientation.signs 21 0x53b993b8937597b39871937193b797b591b5917587b3b573b5327532537132b0b370b270734071407130)) = box20987_11_gram24_run0 := by decide +kernel

private theorem box20987_11_gram24_run : box20987_11_gram23_left.bind (run row20987Orientation.signs 21 0x53b993b8937597b39871937193b797b591b5917587b3b573b5327532537132b0b370b270734071407130) = box20987_11_gram24_run0 :=
  box20987_11_gram24_run0_eq

def box20987_11_gram24 : Tree 12 := .close 21 0x53b993b8937597b39871937193b797b591b5917587b3b573b5327532537132b0b370b270734071407130
private theorem box20987_11_gram24_checked : box20987_11_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_11_gram24_run (by decide +kernel)

private def box20987_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram23_right.bind (run row20987Orientation.signs 32 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b380b3a783b2739173a463875382536072b5327532703297b1537132b0b370b2707640634071406140b32085b953b993b89375917593b4b573b2736072b5327532703297b194b198718571537132b0b470b370b27076407140b430b130b32097b591b5917587b382736072b53275327032537132b0b370b2707640714071307320))).map Grid.toRows)
private def box20987_11_gram25_run0 : Option (Grid 12) := box20987_11_gram25_run0Rows.map Grid.ofRows
private theorem box20987_11_gram25_run0_eq : (box20987_11_gram23_right.bind (run row20987Orientation.signs 32 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b380b3a783b2739173a463875382536072b5327532703297b1537132b0b370b2707640634071406140b32085b953b993b89375917593b4b573b2736072b5327532703297b194b198718571537132b0b470b370b27076407140b430b130b32097b591b5917587b382736072b53275327032537132b0b370b2707640714071307320)) = box20987_11_gram25_run0 := by decide +kernel

private def box20987_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram25_run0.bind (run row20987Orientation.signs 32 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b380b3a783b2739173a463875382536072b5327532703297b1537132b0b370b2707640634071406140b32085b953b993b89375917593b4b573b2736072b5327532))).map Grid.toRows)
private def box20987_11_gram25_run32 : Option (Grid 12) := box20987_11_gram25_run32Rows.map Grid.ofRows
private theorem box20987_11_gram25_run32_eq : (box20987_11_gram25_run0.bind (run row20987Orientation.signs 32 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b380b3a783b2739173a463875382536072b5327532703297b1537132b0b370b2707640634071406140b32085b953b993b89375917593b4b573b2736072b5327532)) = box20987_11_gram25_run32 := by decide +kernel

private def box20987_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram25_run32.bind (run row20987Orientation.signs 32 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b3))).map Grid.toRows)
private def box20987_11_gram25_run64 : Option (Grid 12) := box20987_11_gram25_run64Rows.map Grid.ofRows
private theorem box20987_11_gram25_run64_eq : (box20987_11_gram25_run32.bind (run row20987Orientation.signs 32 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b3)) = box20987_11_gram25_run64 := by decide +kernel

private def box20987_11_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram25_run64.bind (run row20987Orientation.signs 4 0x93a898b7a397a387))).map Grid.toRows)
private def box20987_11_gram25_run96 : Option (Grid 12) := box20987_11_gram25_run96Rows.map Grid.ofRows
private theorem box20987_11_gram25_run96_eq : (box20987_11_gram25_run64.bind (run row20987Orientation.signs 4 0x93a898b7a397a387)) = box20987_11_gram25_run96 := by decide +kernel

private theorem box20987_11_gram25_run : box20987_11_gram23_right.bind (run row20987Orientation.signs 100 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b380b3a783b2739173a463875382536072b5327532703297b1537132b0b370b2707640634071406140b32085b953b993b89375917593b4b573b2736072b5327532703297b194b198718571537132b0b470b370b27076407140b430b130b32097b591b5917587b382736072b53275327032537132b0b370b2707640714071307320) = box20987_11_gram25_run96 :=
  run_from_eq row20987Orientation.signs 32 68 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b380b3a783b2739173a463875382536072b5327532703297b1537132b0b370b2707640634071406140b32085b953b993b89375917593b4b573b2736072b5327532703297b194b198718571537132b0b470b370b27076407140b430b130b32097b591b5917587b382736072b53275327032537132b0b370b2707640714071307320 box20987_11_gram25_run0_eq (run_from_eq row20987Orientation.signs 32 36 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b380b3a783b2739173a463875382536072b5327532703297b1537132b0b370b2707640634071406140b32085b953b993b89375917593b4b573b2736072b5327532 box20987_11_gram25_run32_eq (run_from_eq row20987Orientation.signs 32 4 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b3 box20987_11_gram25_run64_eq (box20987_11_gram25_run96_eq)))

def box20987_11_gram25 : Tree 12 := .close 100 0x93a898b7a397a387a7959875937597b387b3a783a57397538753b38275325371a76182b032b0b27071406140b32085b953b9a1b993b880b7b5979875a37593759175a764a16497b380b3a783b2739173a463875382536072b5327532703297b1537132b0b370b2707640634071406140b32085b953b993b89375917593b4b573b2736072b5327532703297b194b198718571537132b0b470b370b27076407140b430b130b32097b591b5917587b382736072b53275327032537132b0b370b2707640714071307320
private theorem box20987_11_gram25_checked : box20987_11_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box20987_11_gram25_run (by decide +kernel)

def box20987_11_gram23 : Tree 12 := .split 8 0x703232b0b270b130703232b0b370b270 0 7 (115628975468641) box20987_11_gram24 box20987_11_gram25
private theorem box20987_11_gram23_checked : box20987_11_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box20987_11_gram23_run box20987_11_gram23_left_eq box20987_11_gram23_right_eq box20987_11_gram24_checked box20987_11_gram25_checked

private def box20987_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram22_right.bind (run row20987Orientation.signs 10 0xb430b130b320703232b0b270703232b0b370b270))).map Grid.toRows)
private def box20987_11_gram26_run0 : Option (Grid 12) := box20987_11_gram26_run0Rows.map Grid.ofRows
private theorem box20987_11_gram26_run0_eq : (box20987_11_gram22_right.bind (run row20987Orientation.signs 10 0xb430b130b320703232b0b270703232b0b370b270)) = box20987_11_gram26_run0 := by decide +kernel

private theorem box20987_11_gram26_run : box20987_11_gram22_right.bind (run row20987Orientation.signs 10 0xb430b130b320703232b0b270703232b0b370b270) = box20987_11_gram26_run0 :=
  box20987_11_gram26_run0_eq

private def box20987_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram26_run0 0 0 0 7 (115748464039202) false).map Grid.toRows)
private def box20987_11_gram26_left : Option (Grid 12) := box20987_11_gram26_leftRows.map Grid.ofRows
private theorem box20987_11_gram26_left_eq : splitChild? row20987Orientation.signs box20987_11_gram26_run0 0 0 0 7 (115748464039202) false = box20987_11_gram26_left := by decide +kernel

private def box20987_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram26_run0 0 0 0 7 (115748464039202) true).map Grid.toRows)
private def box20987_11_gram26_right : Option (Grid 12) := box20987_11_gram26_rightRows.map Grid.ofRows
private theorem box20987_11_gram26_right_eq : splitChild? row20987Orientation.signs box20987_11_gram26_run0 0 0 0 7 (115748464039202) true = box20987_11_gram26_right := by decide +kernel

private def box20987_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram26_left.bind (run row20987Orientation.signs 32 0xb19591859875b17597b3b58385739173817397538753937187b085b993b893b797b591b580b3b573987187b0b340b14097b591b5917580b3b5738073b5327532537132b0b470b370b270734071407130))).map Grid.toRows)
private def box20987_11_gram27_run0 : Option (Grid 12) := box20987_11_gram27_run0Rows.map Grid.ofRows
private theorem box20987_11_gram27_run0_eq : (box20987_11_gram26_left.bind (run row20987Orientation.signs 32 0xb19591859875b17597b3b58385739173817397538753937187b085b993b893b797b591b580b3b573987187b0b340b14097b591b5917580b3b5738073b5327532537132b0b470b370b270734071407130)) = box20987_11_gram27_run0 := by decide +kernel

private def box20987_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram27_run0.bind (run row20987Orientation.signs 8 0xb19591859875b17597b3b58385739173))).map Grid.toRows)
private def box20987_11_gram27_run32 : Option (Grid 12) := box20987_11_gram27_run32Rows.map Grid.ofRows
private theorem box20987_11_gram27_run32_eq : (box20987_11_gram27_run0.bind (run row20987Orientation.signs 8 0xb19591859875b17597b3b58385739173)) = box20987_11_gram27_run32 := by decide +kernel

private theorem box20987_11_gram27_run : box20987_11_gram26_left.bind (run row20987Orientation.signs 40 0xb19591859875b17597b3b58385739173817397538753937187b085b993b893b797b591b580b3b573987187b0b340b14097b591b5917580b3b5738073b5327532537132b0b470b370b270734071407130) = box20987_11_gram27_run32 :=
  run_from_eq row20987Orientation.signs 32 8 0xb19591859875b17597b3b58385739173817397538753937187b085b993b893b797b591b580b3b573987187b0b340b14097b591b5917580b3b5738073b5327532537132b0b470b370b270734071407130 box20987_11_gram27_run0_eq (box20987_11_gram27_run32_eq)

def box20987_11_gram27 : Tree 12 := .close 40 0xb19591859875b17597b3b58385739173817397538753937187b085b993b893b797b591b580b3b573987187b0b340b14097b591b5917580b3b5738073b5327532537132b0b470b370b270734071407130
private theorem box20987_11_gram27_checked : box20987_11_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box20987_11_gram27_run (by decide +kernel)

private def box20987_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram26_right.bind (run row20987Orientation.signs 32 0xb395b375b593b5329371537193b891b593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b53275327032537132b0b370b270714071307320))).map Grid.toRows)
private def box20987_11_gram28_run0 : Option (Grid 12) := box20987_11_gram28_run0Rows.map Grid.ofRows
private theorem box20987_11_gram28_run0_eq : (box20987_11_gram26_right.bind (run row20987Orientation.signs 32 0xb395b375b593b5329371537193b891b593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b53275327032537132b0b370b270714071307320)) = box20987_11_gram28_run0 := by decide +kernel

private def box20987_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram28_run0.bind (run row20987Orientation.signs 6 0xb395b375b593b53293715371))).map Grid.toRows)
private def box20987_11_gram28_run32 : Option (Grid 12) := box20987_11_gram28_run32Rows.map Grid.ofRows
private theorem box20987_11_gram28_run32_eq : (box20987_11_gram28_run0.bind (run row20987Orientation.signs 6 0xb395b375b593b53293715371)) = box20987_11_gram28_run32 := by decide +kernel

private theorem box20987_11_gram28_run : box20987_11_gram26_right.bind (run row20987Orientation.signs 38 0xb395b375b593b5329371537193b891b593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b53275327032537132b0b370b270714071307320) = box20987_11_gram28_run32 :=
  run_from_eq row20987Orientation.signs 32 6 0xb395b375b593b5329371537193b891b593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b53275327032537132b0b370b270714071307320 box20987_11_gram28_run0_eq (box20987_11_gram28_run32_eq)

def box20987_11_gram28 : Tree 12 := .close 38 0xb395b375b593b5329371537193b891b593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b53275327032537132b0b370b270714071307320
private theorem box20987_11_gram28_checked : box20987_11_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box20987_11_gram28_run (by decide +kernel)

def box20987_11_gram26 : Tree 12 := .split 10 0xb430b130b320703232b0b270703232b0b370b270 0 7 (115748464039202) box20987_11_gram27 box20987_11_gram28
private theorem box20987_11_gram26_checked : box20987_11_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box20987_11_gram26_run box20987_11_gram26_left_eq box20987_11_gram26_right_eq box20987_11_gram27_checked box20987_11_gram28_checked

def box20987_11_gram22 : Tree 12 := .split 0 0x0 0 11 (87261221579005) box20987_11_gram23 box20987_11_gram26
private theorem box20987_11_gram22_checked : box20987_11_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_11_gram22_run box20987_11_gram22_left_eq box20987_11_gram22_right_eq box20987_11_gram23_checked box20987_11_gram26_checked

def box20987_11_gram20 : Tree 12 := .split 0 0x0 0 7 (104899333702129) box20987_11_gram21 box20987_11_gram22
theorem box20987_11_gram20_checked : box20987_11_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box20987_11_gram20_run box20987_11_gram20_left_eq box20987_11_gram20_right_eq box20987_11_gram21_checked box20987_11_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
