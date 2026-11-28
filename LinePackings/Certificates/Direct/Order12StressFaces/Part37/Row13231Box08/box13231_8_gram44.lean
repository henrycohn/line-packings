module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.Bounds

/-! # Gram checks for row 13231 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_8_gram44_run : box13231_8_gram22_right.bind (run row13231Orientation.signs 0 0x0) = box13231_8_gram22_right :=
  run_from_zero row13231Orientation.signs 0 box13231_8_gram22_right

private def box13231_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram22_right 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box13231_8_gram44_left : Option (Grid 12) := box13231_8_gram44_leftRows.map Grid.ofRows
private theorem box13231_8_gram44_left_eq : splitChild? row13231Orientation.signs box13231_8_gram22_right 0 0 4 7 (-91561698861648) false = box13231_8_gram44_left := by decide +kernel

private def box13231_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram22_right 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box13231_8_gram44_right : Option (Grid 12) := box13231_8_gram44_rightRows.map Grid.ofRows
private theorem box13231_8_gram44_right_eq : splitChild? row13231Orientation.signs box13231_8_gram22_right 0 0 4 7 (-91561698861648) true = box13231_8_gram44_right := by decide +kernel

private def box13231_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram44_left.bind (run row13231Orientation.signs 7 0xb041a9b754b7b1a764977584ba74))).map Grid.toRows)
private def box13231_8_gram45_run0 : Option (Grid 12) := box13231_8_gram45_run0Rows.map Grid.ofRows
private theorem box13231_8_gram45_run0_eq : (box13231_8_gram44_left.bind (run row13231Orientation.signs 7 0xb041a9b754b7b1a764977584ba74)) = box13231_8_gram45_run0 := by decide +kernel

private theorem box13231_8_gram45_run : box13231_8_gram44_left.bind (run row13231Orientation.signs 7 0xb041a9b754b7b1a764977584ba74) = box13231_8_gram45_run0 :=
  box13231_8_gram45_run0_eq

private def box13231_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram45_run0 0 0 3 4 (90536815209986) false).map Grid.toRows)
private def box13231_8_gram45_left : Option (Grid 12) := box13231_8_gram45_leftRows.map Grid.ofRows
private theorem box13231_8_gram45_left_eq : splitChild? row13231Orientation.signs box13231_8_gram45_run0 0 0 3 4 (90536815209986) false = box13231_8_gram45_left := by decide +kernel

private def box13231_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram45_run0 0 0 3 4 (90536815209986) true).map Grid.toRows)
private def box13231_8_gram45_right : Option (Grid 12) := box13231_8_gram45_rightRows.map Grid.ofRows
private theorem box13231_8_gram45_right_eq : splitChild? row13231Orientation.signs box13231_8_gram45_run0 0 0 3 4 (90536815209986) true = box13231_8_gram45_right := by decide +kernel

private def box13231_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram45_left.bind (run row13231Orientation.signs 6 0xb043b054504354b390414031))).map Grid.toRows)
private def box13231_8_gram46_run0 : Option (Grid 12) := box13231_8_gram46_run0Rows.map Grid.ofRows
private theorem box13231_8_gram46_run0_eq : (box13231_8_gram45_left.bind (run row13231Orientation.signs 6 0xb043b054504354b390414031)) = box13231_8_gram46_run0 := by decide +kernel

private theorem box13231_8_gram46_run : box13231_8_gram45_left.bind (run row13231Orientation.signs 6 0xb043b054504354b390414031) = box13231_8_gram46_run0 :=
  box13231_8_gram46_run0_eq

private def box13231_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram46_run0 0 0 4 7 (-103116809605574) false).map Grid.toRows)
private def box13231_8_gram46_left : Option (Grid 12) := box13231_8_gram46_leftRows.map Grid.ofRows
private theorem box13231_8_gram46_left_eq : splitChild? row13231Orientation.signs box13231_8_gram46_run0 0 0 4 7 (-103116809605574) false = box13231_8_gram46_left := by decide +kernel

private def box13231_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram46_run0 0 0 4 7 (-103116809605574) true).map Grid.toRows)
private def box13231_8_gram46_right : Option (Grid 12) := box13231_8_gram46_rightRows.map Grid.ofRows
private theorem box13231_8_gram46_right_eq : splitChild? row13231Orientation.signs box13231_8_gram46_run0 0 0 4 7 (-103116809605574) true = box13231_8_gram46_right := by decide +kernel

private def box13231_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram46_left.bind (run row13231Orientation.signs 14 0xb28582a0a8b7b84070838043a230a296a3b4a0b4b9a4ba74a9748473))).map Grid.toRows)
private def box13231_8_gram47_run0 : Option (Grid 12) := box13231_8_gram47_run0Rows.map Grid.ofRows
private theorem box13231_8_gram47_run0_eq : (box13231_8_gram46_left.bind (run row13231Orientation.signs 14 0xb28582a0a8b7b84070838043a230a296a3b4a0b4b9a4ba74a9748473)) = box13231_8_gram47_run0 := by decide +kernel

private theorem box13231_8_gram47_run : box13231_8_gram46_left.bind (run row13231Orientation.signs 14 0xb28582a0a8b7b84070838043a230a296a3b4a0b4b9a4ba74a9748473) = box13231_8_gram47_run0 :=
  box13231_8_gram47_run0_eq

private def box13231_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram47_run0 0 0 3 4 (79152518408003) false).map Grid.toRows)
private def box13231_8_gram47_left : Option (Grid 12) := box13231_8_gram47_leftRows.map Grid.ofRows
private theorem box13231_8_gram47_left_eq : splitChild? row13231Orientation.signs box13231_8_gram47_run0 0 0 3 4 (79152518408003) false = box13231_8_gram47_left := by decide +kernel

private def box13231_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram47_run0 0 0 3 4 (79152518408003) true).map Grid.toRows)
private def box13231_8_gram47_right : Option (Grid 12) := box13231_8_gram47_rightRows.map Grid.ofRows
private theorem box13231_8_gram47_right_eq : splitChild? row13231Orientation.signs box13231_8_gram47_run0 0 0 3 4 (79152518408003) true = box13231_8_gram47_right := by decide +kernel

private def box13231_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram47_left.bind (run row13231Orientation.signs 19 0x312032b9219792a6a2b3b253714372a032a0a23072307130a3b4a0b4b374b074b04370434031))).map Grid.toRows)
private def box13231_8_gram48_run0 : Option (Grid 12) := box13231_8_gram48_run0Rows.map Grid.ofRows
private theorem box13231_8_gram48_run0_eq : (box13231_8_gram47_left.bind (run row13231Orientation.signs 19 0x312032b9219792a6a2b3b253714372a032a0a23072307130a3b4a0b4b374b074b04370434031)) = box13231_8_gram48_run0 := by decide +kernel

private theorem box13231_8_gram48_run : box13231_8_gram47_left.bind (run row13231Orientation.signs 19 0x312032b9219792a6a2b3b253714372a032a0a23072307130a3b4a0b4b374b074b04370434031) = box13231_8_gram48_run0 :=
  box13231_8_gram48_run0_eq

def box13231_8_gram48 : Tree 12 := .close 19 0x312032b9219792a6a2b3b253714372a032a0a23072307130a3b4a0b4b374b074b04370434031
private theorem box13231_8_gram48_checked : box13231_8_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram48_run (by decide +kernel)

private def box13231_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram47_right.bind (run row13231Orientation.signs 17 0x312032b92197b38792a6b28582a072a0b840a2307230a0b4a3748473b04370434031))).map Grid.toRows)
private def box13231_8_gram49_run0 : Option (Grid 12) := box13231_8_gram49_run0Rows.map Grid.ofRows
private theorem box13231_8_gram49_run0_eq : (box13231_8_gram47_right.bind (run row13231Orientation.signs 17 0x312032b92197b38792a6b28582a072a0b840a2307230a0b4a3748473b04370434031)) = box13231_8_gram49_run0 := by decide +kernel

private theorem box13231_8_gram49_run : box13231_8_gram47_right.bind (run row13231Orientation.signs 17 0x312032b92197b38792a6b28582a072a0b840a2307230a0b4a3748473b04370434031) = box13231_8_gram49_run0 :=
  box13231_8_gram49_run0_eq

def box13231_8_gram49 : Tree 12 := .close 17 0x312032b92197b38792a6b28582a072a0b840a2307230a0b4a3748473b04370434031
private theorem box13231_8_gram49_checked : box13231_8_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram49_run (by decide +kernel)

def box13231_8_gram47 : Tree 12 := .split 14 0xb28582a0a8b7b84070838043a230a296a3b4a0b4b9a4ba74a9748473 3 4 (79152518408003) box13231_8_gram48 box13231_8_gram49
private theorem box13231_8_gram47_checked : box13231_8_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram47_run box13231_8_gram47_left_eq box13231_8_gram47_right_eq box13231_8_gram48_checked box13231_8_gram49_checked

private def box13231_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram46_right.bind (run row13231Orientation.signs 6 0xa296a3b4b9a4ba74a974b374))).map Grid.toRows)
private def box13231_8_gram50_run0 : Option (Grid 12) := box13231_8_gram50_run0Rows.map Grid.ofRows
private theorem box13231_8_gram50_run0_eq : (box13231_8_gram46_right.bind (run row13231Orientation.signs 6 0xa296a3b4b9a4ba74a974b374)) = box13231_8_gram50_run0 := by decide +kernel

private theorem box13231_8_gram50_run : box13231_8_gram46_right.bind (run row13231Orientation.signs 6 0xa296a3b4b9a4ba74a974b374) = box13231_8_gram50_run0 :=
  box13231_8_gram50_run0_eq

private def box13231_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram50_run0 0 0 3 4 (79152518408003) false).map Grid.toRows)
private def box13231_8_gram50_left : Option (Grid 12) := box13231_8_gram50_leftRows.map Grid.ofRows
private theorem box13231_8_gram50_left_eq : splitChild? row13231Orientation.signs box13231_8_gram50_run0 0 0 3 4 (79152518408003) false = box13231_8_gram50_left := by decide +kernel

private def box13231_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram50_run0 0 0 3 4 (79152518408003) true).map Grid.toRows)
private def box13231_8_gram50_right : Option (Grid 12) := box13231_8_gram50_rightRows.map Grid.ofRows
private theorem box13231_8_gram50_right_eq : splitChild? row13231Orientation.signs box13231_8_gram50_run0 0 0 3 4 (79152518408003) true = box13231_8_gram50_right := by decide +kernel

private def box13231_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram50_left.bind (run row13231Orientation.signs 24 0x20b9b2a992a6a2969084a2b392b3b253804332a0b250a230b3a790a6a0b49384a374b07490748473b043704350434031))).map Grid.toRows)
private def box13231_8_gram51_run0 : Option (Grid 12) := box13231_8_gram51_run0Rows.map Grid.ofRows
private theorem box13231_8_gram51_run0_eq : (box13231_8_gram50_left.bind (run row13231Orientation.signs 24 0x20b9b2a992a6a2969084a2b392b3b253804332a0b250a230b3a790a6a0b49384a374b07490748473b043704350434031)) = box13231_8_gram51_run0 := by decide +kernel

private theorem box13231_8_gram51_run : box13231_8_gram50_left.bind (run row13231Orientation.signs 24 0x20b9b2a992a6a2969084a2b392b3b253804332a0b250a230b3a790a6a0b49384a374b07490748473b043704350434031) = box13231_8_gram51_run0 :=
  box13231_8_gram51_run0_eq

def box13231_8_gram51 : Tree 12 := .close 24 0x20b9b2a992a6a2969084a2b392b3b253804332a0b250a230b3a790a6a0b49384a374b07490748473b043704350434031
private theorem box13231_8_gram51_checked : box13231_8_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram51_run (by decide +kernel)

private def box13231_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram50_right.bind (run row13231Orientation.signs 16 0x20b992a6a2b3b25332a0b250a230b3a7a0b4a374b0749074b043704350434031))).map Grid.toRows)
private def box13231_8_gram52_run0 : Option (Grid 12) := box13231_8_gram52_run0Rows.map Grid.ofRows
private theorem box13231_8_gram52_run0_eq : (box13231_8_gram50_right.bind (run row13231Orientation.signs 16 0x20b992a6a2b3b25332a0b250a230b3a7a0b4a374b0749074b043704350434031)) = box13231_8_gram52_run0 := by decide +kernel

private theorem box13231_8_gram52_run : box13231_8_gram50_right.bind (run row13231Orientation.signs 16 0x20b992a6a2b3b25332a0b250a230b3a7a0b4a374b0749074b043704350434031) = box13231_8_gram52_run0 :=
  box13231_8_gram52_run0_eq

def box13231_8_gram52 : Tree 12 := .close 16 0x20b992a6a2b3b25332a0b250a230b3a7a0b4a374b0749074b043704350434031
private theorem box13231_8_gram52_checked : box13231_8_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram52_run (by decide +kernel)

def box13231_8_gram50 : Tree 12 := .split 6 0xa296a3b4b9a4ba74a974b374 3 4 (79152518408003) box13231_8_gram51 box13231_8_gram52
private theorem box13231_8_gram50_checked : box13231_8_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram50_run box13231_8_gram50_left_eq box13231_8_gram50_right_eq box13231_8_gram51_checked box13231_8_gram52_checked

def box13231_8_gram46 : Tree 12 := .split 6 0xb043b054504354b390414031 4 7 (-103116809605574) box13231_8_gram47 box13231_8_gram50
private theorem box13231_8_gram46_checked : box13231_8_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram46_run box13231_8_gram46_left_eq box13231_8_gram46_right_eq box13231_8_gram47_checked box13231_8_gram50_checked

private def box13231_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram45_right.bind (run row13231Orientation.signs 32 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b0439043804390b24231403192b0b8403240a23021304310b38792a6a0b4a374b074907442b370838473b253b04390438043704342314031b8403240a230723021304310b387a0b4a374b07470838473b243b04380437043904142314031b8403240213043104210b07470838473b04380434031324043104210937442b384734031))).map Grid.toRows)
private def box13231_8_gram53_run0 : Option (Grid 12) := box13231_8_gram53_run0Rows.map Grid.ofRows
private theorem box13231_8_gram53_run0_eq : (box13231_8_gram45_right.bind (run row13231Orientation.signs 32 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b0439043804390b24231403192b0b8403240a23021304310b38792a6a0b4a374b074907442b370838473b253b04390438043704342314031b8403240a230723021304310b387a0b4a374b07470838473b243b04380437043904142314031b8403240213043104210b07470838473b04380434031324043104210937442b384734031)) = box13231_8_gram53_run0 := by decide +kernel

private def box13231_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram53_run0.bind (run row13231Orientation.signs 32 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b0439043804390b24231403192b0b8403240a23021304310b38792a6a0b4a374b074907442b370838473b253b04390438043704342314031b8403240a23072302130))).map Grid.toRows)
private def box13231_8_gram53_run32 : Option (Grid 12) := box13231_8_gram53_run32Rows.map Grid.ofRows
private theorem box13231_8_gram53_run32_eq : (box13231_8_gram53_run0.bind (run row13231Orientation.signs 32 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b0439043804390b24231403192b0b8403240a23021304310b38792a6a0b4a374b074907442b370838473b253b04390438043704342314031b8403240a23072302130)) = box13231_8_gram53_run32 := by decide +kernel

private def box13231_8_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram53_run32.bind (run row13231Orientation.signs 32 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b043))).map Grid.toRows)
private def box13231_8_gram53_run64 : Option (Grid 12) := box13231_8_gram53_run64Rows.map Grid.ofRows
private theorem box13231_8_gram53_run64_eq : (box13231_8_gram53_run32.bind (run row13231Orientation.signs 32 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b043)) = box13231_8_gram53_run64 := by decide +kernel

private def box13231_8_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram53_run64.bind (run row13231Orientation.signs 18 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130))).map Grid.toRows)
private def box13231_8_gram53_run96 : Option (Grid 12) := box13231_8_gram53_run96Rows.map Grid.ofRows
private theorem box13231_8_gram53_run96_eq : (box13231_8_gram53_run64.bind (run row13231Orientation.signs 18 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130)) = box13231_8_gram53_run96 := by decide +kernel

private theorem box13231_8_gram53_run : box13231_8_gram45_right.bind (run row13231Orientation.signs 114 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b0439043804390b24231403192b0b8403240a23021304310b38792a6a0b4a374b074907442b370838473b253b04390438043704342314031b8403240a230723021304310b387a0b4a374b07470838473b243b04380437043904142314031b8403240213043104210b07470838473b04380434031324043104210937442b384734031) = box13231_8_gram53_run96 :=
  run_from_eq row13231Orientation.signs 32 82 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b0439043804390b24231403192b0b8403240a23021304310b38792a6a0b4a374b074907442b370838473b253b04390438043704342314031b8403240a230723021304310b387a0b4a374b07470838473b243b04380437043904142314031b8403240213043104210b07470838473b04380434031324043104210937442b384734031 box13231_8_gram53_run0_eq (run_from_eq row13231Orientation.signs 32 50 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b0439043804390b24231403192b0b8403240a23021304310b38792a6a0b4a374b074907442b370838473b253b04390438043704342314031b8403240a23072302130 box13231_8_gram53_run32_eq (run_from_eq row13231Orientation.signs 32 18 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b043 box13231_8_gram53_run64_eq (box13231_8_gram53_run96_eq)))

def box13231_8_gram53 : Tree 12 := .close 114 0xb2a3a273b253a372ba42b342534272a1a2714231b29072904290b9409240724032402130a320431072b9b38792a642a6a296a1b4a0b4b87454b3a2b3b253b143904390b24231403192b08490b940b8403240b14021304310b38792a64296a374b253b0439043804390b24231403192b0b8403240a23021304310b38792a6a0b4a374b074907442b370838473b253b04390438043704342314031b8403240a230723021304310b387a0b4a374b07470838473b243b04380437043904142314031b8403240213043104210b07470838473b04380434031324043104210937442b384734031
private theorem box13231_8_gram53_checked : box13231_8_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram53_run (by decide +kernel)

def box13231_8_gram45 : Tree 12 := .split 7 0xb041a9b754b7b1a764977584ba74 3 4 (90536815209986) box13231_8_gram46 box13231_8_gram53
private theorem box13231_8_gram45_checked : box13231_8_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram45_run box13231_8_gram45_left_eq box13231_8_gram45_right_eq box13231_8_gram46_checked box13231_8_gram53_checked

private def box13231_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram44_right.bind (run row13231Orientation.signs 6 0xb9a4a974b041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_8_gram54_run0 : Option (Grid 12) := box13231_8_gram54_run0Rows.map Grid.ofRows
private theorem box13231_8_gram54_run0_eq : (box13231_8_gram44_right.bind (run row13231Orientation.signs 6 0xb9a4a974b041a9b7b1a7ba74)) = box13231_8_gram54_run0 := by decide +kernel

private theorem box13231_8_gram54_run : box13231_8_gram44_right.bind (run row13231Orientation.signs 6 0xb9a4a974b041a9b7b1a7ba74) = box13231_8_gram54_run0 :=
  box13231_8_gram54_run0_eq

private def box13231_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram54_run0 0 0 3 4 (90536815209986) false).map Grid.toRows)
private def box13231_8_gram54_left : Option (Grid 12) := box13231_8_gram54_leftRows.map Grid.ofRows
private theorem box13231_8_gram54_left_eq : splitChild? row13231Orientation.signs box13231_8_gram54_run0 0 0 3 4 (90536815209986) false = box13231_8_gram54_left := by decide +kernel

private def box13231_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram54_run0 0 0 3 4 (90536815209986) true).map Grid.toRows)
private def box13231_8_gram54_right : Option (Grid 12) := box13231_8_gram54_rightRows.map Grid.ofRows
private theorem box13231_8_gram54_right_eq : splitChild? row13231Orientation.signs box13231_8_gram54_run0 0 0 3 4 (90536815209986) true = box13231_8_gram54_right := by decide +kernel

private def box13231_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram54_left.bind (run row13231Orientation.signs 4 0x7230b04370434031))).map Grid.toRows)
private def box13231_8_gram55_run0 : Option (Grid 12) := box13231_8_gram55_run0Rows.map Grid.ofRows
private theorem box13231_8_gram55_run0_eq : (box13231_8_gram54_left.bind (run row13231Orientation.signs 4 0x7230b04370434031)) = box13231_8_gram55_run0 := by decide +kernel

private theorem box13231_8_gram55_run : box13231_8_gram54_left.bind (run row13231Orientation.signs 4 0x7230b04370434031) = box13231_8_gram55_run0 :=
  box13231_8_gram55_run0_eq

private def box13231_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram55_run0 0 0 4 7 (-80006588117722) false).map Grid.toRows)
private def box13231_8_gram55_left : Option (Grid 12) := box13231_8_gram55_leftRows.map Grid.ofRows
private theorem box13231_8_gram55_left_eq : splitChild? row13231Orientation.signs box13231_8_gram55_run0 0 0 4 7 (-80006588117722) false = box13231_8_gram55_left := by decide +kernel

private def box13231_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram55_run0 0 0 4 7 (-80006588117722) true).map Grid.toRows)
private def box13231_8_gram55_right : Option (Grid 12) := box13231_8_gram55_rightRows.map Grid.ofRows
private theorem box13231_8_gram55_right_eq : splitChild? row13231Orientation.signs box13231_8_gram55_run0 0 0 4 7 (-80006588117722) true = box13231_8_gram55_right := by decide +kernel

private def box13231_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram55_left.bind (run row13231Orientation.signs 32 0xa29692a4a2b3b2534253324042a6a296b2544253927172a032a02130421042a6a29654b3927172a032a02130b3a7a296a374927172a032a0723064a992a6a296a3b4a0b4ba74a974a3749174b07471437043))).map Grid.toRows)
private def box13231_8_gram56_run0 : Option (Grid 12) := box13231_8_gram56_run0Rows.map Grid.ofRows
private theorem box13231_8_gram56_run0_eq : (box13231_8_gram55_left.bind (run row13231Orientation.signs 32 0xa29692a4a2b3b2534253324042a6a296b2544253927172a032a02130421042a6a29654b3927172a032a02130b3a7a296a374927172a032a0723064a992a6a296a3b4a0b4ba74a974a3749174b07471437043)) = box13231_8_gram56_run0 := by decide +kernel

private def box13231_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram56_run0.bind (run row13231Orientation.signs 9 0xa29692a4a2b3b2534253324042a6a296b254))).map Grid.toRows)
private def box13231_8_gram56_run32 : Option (Grid 12) := box13231_8_gram56_run32Rows.map Grid.ofRows
private theorem box13231_8_gram56_run32_eq : (box13231_8_gram56_run0.bind (run row13231Orientation.signs 9 0xa29692a4a2b3b2534253324042a6a296b254)) = box13231_8_gram56_run32 := by decide +kernel

private theorem box13231_8_gram56_run : box13231_8_gram55_left.bind (run row13231Orientation.signs 41 0xa29692a4a2b3b2534253324042a6a296b2544253927172a032a02130421042a6a29654b3927172a032a02130b3a7a296a374927172a032a0723064a992a6a296a3b4a0b4ba74a974a3749174b07471437043) = box13231_8_gram56_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0xa29692a4a2b3b2534253324042a6a296b2544253927172a032a02130421042a6a29654b3927172a032a02130b3a7a296a374927172a032a0723064a992a6a296a3b4a0b4ba74a974a3749174b07471437043 box13231_8_gram56_run0_eq (box13231_8_gram56_run32_eq)

def box13231_8_gram56 : Tree 12 := .close 41 0xa29692a4a2b3b2534253324042a6a296b2544253927172a032a02130421042a6a29654b3927172a032a02130b3a7a296a374927172a032a0723064a992a6a296a3b4a0b4ba74a974a3749174b07471437043
private theorem box13231_8_gram56_checked : box13231_8_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram56_run (by decide +kernel)

private def box13231_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram55_right.bind (run row13231Orientation.signs 32 0x32baa29692b3b2533240421042a6a296b285927182a072a02130b3a7a296a374b8538043927172a032a064a9a296a3b4a0b49384ba74a974b374a3749174b074847371437043))).map Grid.toRows)
private def box13231_8_gram57_run0 : Option (Grid 12) := box13231_8_gram57_run0Rows.map Grid.ofRows
private theorem box13231_8_gram57_run0_eq : (box13231_8_gram55_right.bind (run row13231Orientation.signs 32 0x32baa29692b3b2533240421042a6a296b285927182a072a02130b3a7a296a374b8538043927172a032a064a9a296a3b4a0b49384ba74a974b374a3749174b074847371437043)) = box13231_8_gram57_run0 := by decide +kernel

private def box13231_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram57_run0.bind (run row13231Orientation.signs 3 0x32baa29692b3))).map Grid.toRows)
private def box13231_8_gram57_run32 : Option (Grid 12) := box13231_8_gram57_run32Rows.map Grid.ofRows
private theorem box13231_8_gram57_run32_eq : (box13231_8_gram57_run0.bind (run row13231Orientation.signs 3 0x32baa29692b3)) = box13231_8_gram57_run32 := by decide +kernel

private theorem box13231_8_gram57_run : box13231_8_gram55_right.bind (run row13231Orientation.signs 35 0x32baa29692b3b2533240421042a6a296b285927182a072a02130b3a7a296a374b8538043927172a032a064a9a296a3b4a0b49384ba74a974b374a3749174b074847371437043) = box13231_8_gram57_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x32baa29692b3b2533240421042a6a296b285927182a072a02130b3a7a296a374b8538043927172a032a064a9a296a3b4a0b49384ba74a974b374a3749174b074847371437043 box13231_8_gram57_run0_eq (box13231_8_gram57_run32_eq)

def box13231_8_gram57 : Tree 12 := .close 35 0x32baa29692b3b2533240421042a6a296b285927182a072a02130b3a7a296a374b8538043927172a032a064a9a296a3b4a0b49384ba74a974b374a3749174b074847371437043
private theorem box13231_8_gram57_checked : box13231_8_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram57_run (by decide +kernel)

def box13231_8_gram55 : Tree 12 := .split 4 0x7230b04370434031 4 7 (-80006588117722) box13231_8_gram56 box13231_8_gram57
private theorem box13231_8_gram55_checked : box13231_8_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram55_run box13231_8_gram55_left_eq box13231_8_gram55_right_eq box13231_8_gram56_checked box13231_8_gram57_checked

private def box13231_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram54_right.bind (run row13231Orientation.signs 32 0x20b992a6a294b25390b2423192b032b0a230213092a6a0b49074b253b243b04340313240a2304310a0b4a374b074b0437043904142314031324021304310421070838043403132404310421042b384734031))).map Grid.toRows)
private def box13231_8_gram58_run0 : Option (Grid 12) := box13231_8_gram58_run0Rows.map Grid.ofRows
private theorem box13231_8_gram58_run0_eq : (box13231_8_gram54_right.bind (run row13231Orientation.signs 32 0x20b992a6a294b25390b2423192b032b0a230213092a6a0b49074b253b243b04340313240a2304310a0b4a374b074b0437043904142314031324021304310421070838043403132404310421042b384734031)) = box13231_8_gram58_run0 := by decide +kernel

private def box13231_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram58_run0.bind (run row13231Orientation.signs 9 0x20b992a6a294b25390b2423192b032b0a230))).map Grid.toRows)
private def box13231_8_gram58_run32 : Option (Grid 12) := box13231_8_gram58_run32Rows.map Grid.ofRows
private theorem box13231_8_gram58_run32_eq : (box13231_8_gram58_run0.bind (run row13231Orientation.signs 9 0x20b992a6a294b25390b2423192b032b0a230)) = box13231_8_gram58_run32 := by decide +kernel

private theorem box13231_8_gram58_run : box13231_8_gram54_right.bind (run row13231Orientation.signs 41 0x20b992a6a294b25390b2423192b032b0a230213092a6a0b49074b253b243b04340313240a2304310a0b4a374b074b0437043904142314031324021304310421070838043403132404310421042b384734031) = box13231_8_gram58_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0x20b992a6a294b25390b2423192b032b0a230213092a6a0b49074b253b243b04340313240a2304310a0b4a374b074b0437043904142314031324021304310421070838043403132404310421042b384734031 box13231_8_gram58_run0_eq (box13231_8_gram58_run32_eq)

def box13231_8_gram58 : Tree 12 := .close 41 0x20b992a6a294b25390b2423192b032b0a230213092a6a0b49074b253b243b04340313240a2304310a0b4a374b074b0437043904142314031324021304310421070838043403132404310421042b384734031
private theorem box13231_8_gram58_checked : box13231_8_gram58.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram58_run (by decide +kernel)

def box13231_8_gram54 : Tree 12 := .split 6 0xb9a4a974b041a9b7b1a7ba74 3 4 (90536815209986) box13231_8_gram55 box13231_8_gram58
private theorem box13231_8_gram54_checked : box13231_8_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram54_run box13231_8_gram54_left_eq box13231_8_gram54_right_eq box13231_8_gram55_checked box13231_8_gram58_checked

def box13231_8_gram44 : Tree 12 := .split 0 0x0 4 7 (-91561698861648) box13231_8_gram45 box13231_8_gram54
theorem box13231_8_gram44_checked : box13231_8_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram44_run box13231_8_gram44_left_eq box13231_8_gram44_right_eq box13231_8_gram45_checked box13231_8_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
