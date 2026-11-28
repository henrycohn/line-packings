module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.Bounds

/-! # Gram checks for row 13231 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_9_gram46_run : box13231_9_gram24_right.bind (run row13231Orientation.signs 0 0x0) = box13231_9_gram24_right :=
  run_from_zero row13231Orientation.signs 0 box13231_9_gram24_right

private def box13231_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram24_right 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box13231_9_gram46_left : Option (Grid 12) := box13231_9_gram46_leftRows.map Grid.ofRows
private theorem box13231_9_gram46_left_eq : splitChild? row13231Orientation.signs box13231_9_gram24_right 0 0 4 7 (-92379220116637) false = box13231_9_gram46_left := by decide +kernel

private def box13231_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram24_right 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box13231_9_gram46_right : Option (Grid 12) := box13231_9_gram46_rightRows.map Grid.ofRows
private theorem box13231_9_gram46_right_eq : splitChild? row13231Orientation.signs box13231_9_gram24_right 0 0 4 7 (-92379220116637) true = box13231_9_gram46_right := by decide +kernel

private def box13231_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram46_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74))).map Grid.toRows)
private def box13231_9_gram47_run0 : Option (Grid 12) := box13231_9_gram47_run0Rows.map Grid.ofRows
private theorem box13231_9_gram47_run0_eq : (box13231_9_gram46_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74)) = box13231_9_gram47_run0 := by decide +kernel

private theorem box13231_9_gram47_run : box13231_9_gram46_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74) = box13231_9_gram47_run0 :=
  box13231_9_gram47_run0_eq

private def box13231_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram47_run0 0 0 3 4 (90892233129131) false).map Grid.toRows)
private def box13231_9_gram47_left : Option (Grid 12) := box13231_9_gram47_leftRows.map Grid.ofRows
private theorem box13231_9_gram47_left_eq : splitChild? row13231Orientation.signs box13231_9_gram47_run0 0 0 3 4 (90892233129131) false = box13231_9_gram47_left := by decide +kernel

private def box13231_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram47_run0 0 0 3 4 (90892233129131) true).map Grid.toRows)
private def box13231_9_gram47_right : Option (Grid 12) := box13231_9_gram47_rightRows.map Grid.ofRows
private theorem box13231_9_gram47_right_eq : splitChild? row13231Orientation.signs box13231_9_gram47_run0 0 0 3 4 (90892233129131) true = box13231_9_gram47_right := by decide +kernel

private def box13231_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram47_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031))).map Grid.toRows)
private def box13231_9_gram48_run0 : Option (Grid 12) := box13231_9_gram48_run0Rows.map Grid.ofRows
private theorem box13231_9_gram48_run0_eq : (box13231_9_gram47_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031)) = box13231_9_gram48_run0 := by decide +kernel

private theorem box13231_9_gram48_run : box13231_9_gram47_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031) = box13231_9_gram48_run0 :=
  box13231_9_gram48_run0_eq

private def box13231_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram48_run0 0 0 4 7 (-103889522325758) false).map Grid.toRows)
private def box13231_9_gram48_left : Option (Grid 12) := box13231_9_gram48_leftRows.map Grid.ofRows
private theorem box13231_9_gram48_left_eq : splitChild? row13231Orientation.signs box13231_9_gram48_run0 0 0 4 7 (-103889522325758) false = box13231_9_gram48_left := by decide +kernel

private def box13231_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram48_run0 0 0 4 7 (-103889522325758) true).map Grid.toRows)
private def box13231_9_gram48_right : Option (Grid 12) := box13231_9_gram48_rightRows.map Grid.ofRows
private theorem box13231_9_gram48_right_eq : splitChild? row13231Orientation.signs box13231_9_gram48_run0 0 0 4 7 (-103889522325758) true = box13231_9_gram48_right := by decide +kernel

private def box13231_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram48_left.bind (run row13231Orientation.signs 8 0xa8b7a296b9a4a974b840a9b7ba748473))).map Grid.toRows)
private def box13231_9_gram49_run0 : Option (Grid 12) := box13231_9_gram49_run0Rows.map Grid.ofRows
private theorem box13231_9_gram49_run0_eq : (box13231_9_gram48_left.bind (run row13231Orientation.signs 8 0xa8b7a296b9a4a974b840a9b7ba748473)) = box13231_9_gram49_run0 := by decide +kernel

private theorem box13231_9_gram49_run : box13231_9_gram48_left.bind (run row13231Orientation.signs 8 0xa8b7a296b9a4a974b840a9b7ba748473) = box13231_9_gram49_run0 :=
  box13231_9_gram49_run0_eq

private def box13231_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram49_run0 0 0 3 4 (79629762084595) false).map Grid.toRows)
private def box13231_9_gram49_left : Option (Grid 12) := box13231_9_gram49_leftRows.map Grid.ofRows
private theorem box13231_9_gram49_left_eq : splitChild? row13231Orientation.signs box13231_9_gram49_run0 0 0 3 4 (79629762084595) false = box13231_9_gram49_left := by decide +kernel

private def box13231_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram49_run0 0 0 3 4 (79629762084595) true).map Grid.toRows)
private def box13231_9_gram49_right : Option (Grid 12) := box13231_9_gram49_rightRows.map Grid.ofRows
private theorem box13231_9_gram49_right_eq : splitChild? row13231Orientation.signs box13231_9_gram49_run0 0 0 3 4 (79629762084595) true = box13231_9_gram49_right := by decide +kernel

private def box13231_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram49_left.bind (run row13231Orientation.signs 25 0xa296a29492b342b3b25332b0b29042b9b3a792a6b285a37482a0b840a230a3b4a0b4b374b07490748473b043804370434031))).map Grid.toRows)
private def box13231_9_gram50_run0 : Option (Grid 12) := box13231_9_gram50_run0Rows.map Grid.ofRows
private theorem box13231_9_gram50_run0_eq : (box13231_9_gram49_left.bind (run row13231Orientation.signs 25 0xa296a29492b342b3b25332b0b29042b9b3a792a6b285a37482a0b840a230a3b4a0b4b374b07490748473b043804370434031)) = box13231_9_gram50_run0 := by decide +kernel

private theorem box13231_9_gram50_run : box13231_9_gram49_left.bind (run row13231Orientation.signs 25 0xa296a29492b342b3b25332b0b29042b9b3a792a6b285a37482a0b840a230a3b4a0b4b374b07490748473b043804370434031) = box13231_9_gram50_run0 :=
  box13231_9_gram50_run0_eq

def box13231_9_gram50 : Tree 12 := .close 25 0xa296a29492b342b3b25332b0b29042b9b3a792a6b285a37482a0b840a230a3b4a0b4b374b07490748473b043804370434031
private theorem box13231_9_gram50_checked : box13231_9_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram50_run (by decide +kernel)

private def box13231_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram49_right.bind (run row13231Orientation.signs 20 0x312032b92197b38792a6b28582a072a0b840a2307230a0b4a374b07470838473b043804370434031))).map Grid.toRows)
private def box13231_9_gram51_run0 : Option (Grid 12) := box13231_9_gram51_run0Rows.map Grid.ofRows
private theorem box13231_9_gram51_run0_eq : (box13231_9_gram49_right.bind (run row13231Orientation.signs 20 0x312032b92197b38792a6b28582a072a0b840a2307230a0b4a374b07470838473b043804370434031)) = box13231_9_gram51_run0 := by decide +kernel

private theorem box13231_9_gram51_run : box13231_9_gram49_right.bind (run row13231Orientation.signs 20 0x312032b92197b38792a6b28582a072a0b840a2307230a0b4a374b07470838473b043804370434031) = box13231_9_gram51_run0 :=
  box13231_9_gram51_run0_eq

def box13231_9_gram51 : Tree 12 := .close 20 0x312032b92197b38792a6b28582a072a0b840a2307230a0b4a374b07470838473b043804370434031
private theorem box13231_9_gram51_checked : box13231_9_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram51_run (by decide +kernel)

def box13231_9_gram49 : Tree 12 := .split 8 0xa8b7a296b9a4a974b840a9b7ba748473 3 4 (79629762084595) box13231_9_gram50 box13231_9_gram51
private theorem box13231_9_gram49_checked : box13231_9_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram49_run box13231_9_gram49_left_eq box13231_9_gram49_right_eq box13231_9_gram50_checked box13231_9_gram51_checked

private def box13231_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram48_right.bind (run row13231Orientation.signs 7 0x54b3a296a3b4b9a4ba74a974b374))).map Grid.toRows)
private def box13231_9_gram52_run0 : Option (Grid 12) := box13231_9_gram52_run0Rows.map Grid.ofRows
private theorem box13231_9_gram52_run0_eq : (box13231_9_gram48_right.bind (run row13231Orientation.signs 7 0x54b3a296a3b4b9a4ba74a974b374)) = box13231_9_gram52_run0 := by decide +kernel

private theorem box13231_9_gram52_run : box13231_9_gram48_right.bind (run row13231Orientation.signs 7 0x54b3a296a3b4b9a4ba74a974b374) = box13231_9_gram52_run0 :=
  box13231_9_gram52_run0_eq

private def box13231_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram52_run0 0 0 3 4 (79629762084595) false).map Grid.toRows)
private def box13231_9_gram52_left : Option (Grid 12) := box13231_9_gram52_leftRows.map Grid.ofRows
private theorem box13231_9_gram52_left_eq : splitChild? row13231Orientation.signs box13231_9_gram52_run0 0 0 3 4 (79629762084595) false = box13231_9_gram52_left := by decide +kernel

private def box13231_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram52_run0 0 0 3 4 (79629762084595) true).map Grid.toRows)
private def box13231_9_gram52_right : Option (Grid 12) := box13231_9_gram52_rightRows.map Grid.ofRows
private theorem box13231_9_gram52_right_eq : splitChild? row13231Orientation.signs box13231_9_gram52_run0 0 0 3 4 (79629762084595) true = box13231_9_gram52_right := by decide +kernel

private def box13231_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram52_left.bind (run row13231Orientation.signs 18 0x32bab3a7a296a2b392b3b25332a0b250a0b49384b374a374b0748473b043704350434031))).map Grid.toRows)
private def box13231_9_gram53_run0 : Option (Grid 12) := box13231_9_gram53_run0Rows.map Grid.ofRows
private theorem box13231_9_gram53_run0_eq : (box13231_9_gram52_left.bind (run row13231Orientation.signs 18 0x32bab3a7a296a2b392b3b25332a0b250a0b49384b374a374b0748473b043704350434031)) = box13231_9_gram53_run0 := by decide +kernel

private theorem box13231_9_gram53_run : box13231_9_gram52_left.bind (run row13231Orientation.signs 18 0x32bab3a7a296a2b392b3b25332a0b250a0b49384b374a374b0748473b043704350434031) = box13231_9_gram53_run0 :=
  box13231_9_gram53_run0_eq

def box13231_9_gram53 : Tree 12 := .close 18 0x32bab3a7a296a2b392b3b25332a0b250a0b49384b374a374b0748473b043704350434031
private theorem box13231_9_gram53_checked : box13231_9_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram53_run (by decide +kernel)

private def box13231_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram52_right.bind (run row13231Orientation.signs 24 0x321032b9219792a6a2b3b25372a032a0b2509340a2307230b3a790a6a0b4a3749174b07490747143b043704350434031))).map Grid.toRows)
private def box13231_9_gram54_run0 : Option (Grid 12) := box13231_9_gram54_run0Rows.map Grid.ofRows
private theorem box13231_9_gram54_run0_eq : (box13231_9_gram52_right.bind (run row13231Orientation.signs 24 0x321032b9219792a6a2b3b25372a032a0b2509340a2307230b3a790a6a0b4a3749174b07490747143b043704350434031)) = box13231_9_gram54_run0 := by decide +kernel

private theorem box13231_9_gram54_run : box13231_9_gram52_right.bind (run row13231Orientation.signs 24 0x321032b9219792a6a2b3b25372a032a0b2509340a2307230b3a790a6a0b4a3749174b07490747143b043704350434031) = box13231_9_gram54_run0 :=
  box13231_9_gram54_run0_eq

def box13231_9_gram54 : Tree 12 := .close 24 0x321032b9219792a6a2b3b25372a032a0b2509340a2307230b3a790a6a0b4a3749174b07490747143b043704350434031
private theorem box13231_9_gram54_checked : box13231_9_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram54_run (by decide +kernel)

def box13231_9_gram52 : Tree 12 := .split 7 0x54b3a296a3b4b9a4ba74a974b374 3 4 (79629762084595) box13231_9_gram53 box13231_9_gram54
private theorem box13231_9_gram52_checked : box13231_9_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram52_run box13231_9_gram52_left_eq box13231_9_gram52_right_eq box13231_9_gram53_checked box13231_9_gram54_checked

def box13231_9_gram48 : Tree 12 := .split 9 0xb043b05470838043504354b3847390414031 4 7 (-103889522325758) box13231_9_gram49 box13231_9_gram52
private theorem box13231_9_gram48_checked : box13231_9_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram48_run box13231_9_gram48_left_eq box13231_9_gram48_right_eq box13231_9_gram49_checked box13231_9_gram52_checked

private def box13231_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram47_right.bind (run row13231Orientation.signs 32 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584b253b043904390b24231403192b0b8403240a23021304310b38792a6a0b4b074907470838473b253b04390438043704342314031b8403240a23021304310a0b4a374b0747083b243b043804342314031324021304310b0a7708384738043704342314031324021304310421090414031324043104210937442b38473a0414031))).map Grid.toRows)
private def box13231_9_gram55_run0 : Option (Grid 12) := box13231_9_gram55_run0Rows.map Grid.ofRows
private theorem box13231_9_gram55_run0_eq : (box13231_9_gram47_right.bind (run row13231Orientation.signs 32 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584b253b043904390b24231403192b0b8403240a23021304310b38792a6a0b4b074907470838473b253b04390438043704342314031b8403240a23021304310a0b4a374b0747083b243b043804342314031324021304310b0a7708384738043704342314031324021304310421090414031324043104210937442b38473a0414031)) = box13231_9_gram55_run0 := by decide +kernel

private def box13231_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram55_run0.bind (run row13231Orientation.signs 32 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584b253b043904390b24231403192b0b8403240a23021304310b38792a6a0b4b074907470838473b253b04390438043704342314031b8403240a23021304310a0b4))).map Grid.toRows)
private def box13231_9_gram55_run32 : Option (Grid 12) := box13231_9_gram55_run32Rows.map Grid.ofRows
private theorem box13231_9_gram55_run32_eq : (box13231_9_gram55_run0.bind (run row13231Orientation.signs 32 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584b253b043904390b24231403192b0b8403240a23021304310b38792a6a0b4b074907470838473b253b04390438043704342314031b8403240a23021304310a0b4)) = box13231_9_gram55_run32 := by decide +kernel

private def box13231_9_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram55_run32.bind (run row13231Orientation.signs 32 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584))).map Grid.toRows)
private def box13231_9_gram55_run64 : Option (Grid 12) := box13231_9_gram55_run64Rows.map Grid.ofRows
private theorem box13231_9_gram55_run64_eq : (box13231_9_gram55_run32.bind (run row13231Orientation.signs 32 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584)) = box13231_9_gram55_run64 := by decide +kernel

private def box13231_9_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram55_run64.bind (run row13231Orientation.signs 15 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b84092408240))).map Grid.toRows)
private def box13231_9_gram55_run96 : Option (Grid 12) := box13231_9_gram55_run96Rows.map Grid.ofRows
private theorem box13231_9_gram55_run96_eq : (box13231_9_gram55_run64.bind (run row13231Orientation.signs 15 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b84092408240)) = box13231_9_gram55_run96 := by decide +kernel

private theorem box13231_9_gram55_run : box13231_9_gram47_right.bind (run row13231Orientation.signs 111 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584b253b043904390b24231403192b0b8403240a23021304310b38792a6a0b4b074907470838473b253b04390438043704342314031b8403240a23021304310a0b4a374b0747083b243b043804342314031324021304310b0a7708384738043704342314031324021304310421090414031324043104210937442b38473a0414031) = box13231_9_gram55_run96 :=
  run_from_eq row13231Orientation.signs 32 79 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584b253b043904390b24231403192b0b8403240a23021304310b38792a6a0b4b074907470838473b253b04390438043704342314031b8403240a23021304310a0b4a374b0747083b243b043804342314031324021304310b0a7708384738043704342314031324021304310421090414031324043104210937442b38473a0414031 box13231_9_gram55_run0_eq (run_from_eq row13231Orientation.signs 32 47 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584b253b043904390b24231403192b0b8403240a23021304310b38792a6a0b4b074907470838473b253b04390438043704342314031b8403240a23021304310a0b4 box13231_9_gram55_run32_eq (run_from_eq row13231Orientation.signs 32 15 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584 box13231_9_gram55_run64_eq (box13231_9_gram55_run96_eq)))

def box13231_9_gram55 : Tree 12 := .close 111 0x20b992a6b285a285a5b38273b043b0929042a5324231b940b8409240824032402130a320431072b9a9b7a8b7b38792a642a6a296a2b3b253b0439043804390b24231403192b08490b940b8407240324021304310b38792a64296a0b4a584b253b043904390b24231403192b0b8403240a23021304310b38792a6a0b4b074907470838473b253b04390438043704342314031b8403240a23021304310a0b4a374b0747083b243b043804342314031324021304310b0a7708384738043704342314031324021304310421090414031324043104210937442b38473a0414031
private theorem box13231_9_gram55_checked : box13231_9_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram55_run (by decide +kernel)

def box13231_9_gram47 : Tree 12 := .split 5 0xa9b754b764977584ba74 3 4 (90892233129131) box13231_9_gram48 box13231_9_gram55
private theorem box13231_9_gram47_checked : box13231_9_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram47_run box13231_9_gram47_left_eq box13231_9_gram47_right_eq box13231_9_gram48_checked box13231_9_gram55_checked

private def box13231_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram46_right.bind (run row13231Orientation.signs 5 0xb041a974a9b7b1a7ba74))).map Grid.toRows)
private def box13231_9_gram56_run0 : Option (Grid 12) := box13231_9_gram56_run0Rows.map Grid.ofRows
private theorem box13231_9_gram56_run0_eq : (box13231_9_gram46_right.bind (run row13231Orientation.signs 5 0xb041a974a9b7b1a7ba74)) = box13231_9_gram56_run0 := by decide +kernel

private theorem box13231_9_gram56_run : box13231_9_gram46_right.bind (run row13231Orientation.signs 5 0xb041a974a9b7b1a7ba74) = box13231_9_gram56_run0 :=
  box13231_9_gram56_run0_eq

private def box13231_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram56_run0 0 0 3 4 (90892233129131) false).map Grid.toRows)
private def box13231_9_gram56_left : Option (Grid 12) := box13231_9_gram56_leftRows.map Grid.ofRows
private theorem box13231_9_gram56_left_eq : splitChild? row13231Orientation.signs box13231_9_gram56_run0 0 0 3 4 (90892233129131) false = box13231_9_gram56_left := by decide +kernel

private def box13231_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram56_run0 0 0 3 4 (90892233129131) true).map Grid.toRows)
private def box13231_9_gram56_right : Option (Grid 12) := box13231_9_gram56_rightRows.map Grid.ofRows
private theorem box13231_9_gram56_right_eq : splitChild? row13231Orientation.signs box13231_9_gram56_run0 0 0 3 4 (90892233129131) true = box13231_9_gram56_right := by decide +kernel

private def box13231_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram56_left.bind (run row13231Orientation.signs 6 0x723042107584b04370434031))).map Grid.toRows)
private def box13231_9_gram57_run0 : Option (Grid 12) := box13231_9_gram57_run0Rows.map Grid.ofRows
private theorem box13231_9_gram57_run0_eq : (box13231_9_gram56_left.bind (run row13231Orientation.signs 6 0x723042107584b04370434031)) = box13231_9_gram57_run0 := by decide +kernel

private theorem box13231_9_gram57_run : box13231_9_gram56_left.bind (run row13231Orientation.signs 6 0x723042107584b04370434031) = box13231_9_gram57_run0 :=
  box13231_9_gram57_run0_eq

private def box13231_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram57_run0 0 0 4 7 (-80868917907517) false).map Grid.toRows)
private def box13231_9_gram57_left : Option (Grid 12) := box13231_9_gram57_leftRows.map Grid.ofRows
private theorem box13231_9_gram57_left_eq : splitChild? row13231Orientation.signs box13231_9_gram57_run0 0 0 4 7 (-80868917907517) false = box13231_9_gram57_left := by decide +kernel

private def box13231_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram57_run0 0 0 4 7 (-80868917907517) true).map Grid.toRows)
private def box13231_9_gram57_right : Option (Grid 12) := box13231_9_gram57_rightRows.map Grid.ofRows
private theorem box13231_9_gram57_right_eq : splitChild? row13231Orientation.signs box13231_9_gram57_run0 0 0 4 7 (-80868917907517) true = box13231_9_gram57_right := by decide +kernel

private def box13231_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram57_left.bind (run row13231Orientation.signs 32 0xa2b7a29672b592a4a2b342b3b2a3b25372a13240213042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a2967543927172a032a021304210a29654b3927132402130b3a7a37442b3b853804372a032a0723064a992a6a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043))).map Grid.toRows)
private def box13231_9_gram58_run0 : Option (Grid 12) := box13231_9_gram58_run0Rows.map Grid.ofRows
private theorem box13231_9_gram58_run0_eq : (box13231_9_gram57_left.bind (run row13231Orientation.signs 32 0xa2b7a29672b592a4a2b342b3b2a3b25372a13240213042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a2967543927172a032a021304210a29654b3927132402130b3a7a37442b3b853804372a032a0723064a992a6a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043)) = box13231_9_gram58_run0 := by decide +kernel

private def box13231_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram58_run0.bind (run row13231Orientation.signs 31 0xa2b7a29672b592a4a2b342b3b2a3b25372a13240213042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a2967543927172a0))).map Grid.toRows)
private def box13231_9_gram58_run32 : Option (Grid 12) := box13231_9_gram58_run32Rows.map Grid.ofRows
private theorem box13231_9_gram58_run32_eq : (box13231_9_gram58_run0.bind (run row13231Orientation.signs 31 0xa2b7a29672b592a4a2b342b3b2a3b25372a13240213042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a2967543927172a0)) = box13231_9_gram58_run32 := by decide +kernel

private theorem box13231_9_gram58_run : box13231_9_gram57_left.bind (run row13231Orientation.signs 63 0xa2b7a29672b592a4a2b342b3b2a3b25372a13240213042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a2967543927172a032a021304210a29654b3927132402130b3a7a37442b3b853804372a032a0723064a992a6a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043) = box13231_9_gram58_run32 :=
  run_from_eq row13231Orientation.signs 32 31 0xa2b7a29672b592a4a2b342b3b2a3b25372a13240213042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a2967543927172a032a021304210a29654b3927132402130b3a7a37442b3b853804372a032a0723064a992a6a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043 box13231_9_gram58_run0_eq (box13231_9_gram58_run32_eq)

def box13231_9_gram58 : Tree 12 := .close 63 0xa2b7a29672b592a4a2b342b3b2a3b25372a13240213042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a2967543927172a032a021304210a29654b3927132402130b3a7a37442b3b853804372a032a0723064a992a6a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043
private theorem box13231_9_gram58_checked : box13231_9_gram58.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram58_run (by decide +kernel)

private def box13231_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram57_right.bind (run row13231Orientation.signs 32 0x92a692a4a2b342b3b253324042a6a2964253927132a07240213042a6a296927172a032a02130b3a7a296a37454b3927172a032a064a9a296a3b4a0b4ba74a974b374a3749174b07471437043))).map Grid.toRows)
private def box13231_9_gram59_run0 : Option (Grid 12) := box13231_9_gram59_run0Rows.map Grid.ofRows
private theorem box13231_9_gram59_run0_eq : (box13231_9_gram57_right.bind (run row13231Orientation.signs 32 0x92a692a4a2b342b3b253324042a6a2964253927132a07240213042a6a296927172a032a02130b3a7a296a37454b3927172a032a064a9a296a3b4a0b4ba74a974b374a3749174b07471437043)) = box13231_9_gram59_run0 := by decide +kernel

private def box13231_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram59_run0.bind (run row13231Orientation.signs 6 0x92a692a4a2b342b3b2533240))).map Grid.toRows)
private def box13231_9_gram59_run32 : Option (Grid 12) := box13231_9_gram59_run32Rows.map Grid.ofRows
private theorem box13231_9_gram59_run32_eq : (box13231_9_gram59_run0.bind (run row13231Orientation.signs 6 0x92a692a4a2b342b3b2533240)) = box13231_9_gram59_run32 := by decide +kernel

private theorem box13231_9_gram59_run : box13231_9_gram57_right.bind (run row13231Orientation.signs 38 0x92a692a4a2b342b3b253324042a6a2964253927132a07240213042a6a296927172a032a02130b3a7a296a37454b3927172a032a064a9a296a3b4a0b4ba74a974b374a3749174b07471437043) = box13231_9_gram59_run32 :=
  run_from_eq row13231Orientation.signs 32 6 0x92a692a4a2b342b3b253324042a6a2964253927132a07240213042a6a296927172a032a02130b3a7a296a37454b3927172a032a064a9a296a3b4a0b4ba74a974b374a3749174b07471437043 box13231_9_gram59_run0_eq (box13231_9_gram59_run32_eq)

def box13231_9_gram59 : Tree 12 := .close 38 0x92a692a4a2b342b3b253324042a6a2964253927132a07240213042a6a296927172a032a02130b3a7a296a37454b3927172a032a064a9a296a3b4a0b4ba74a974b374a3749174b07471437043
private theorem box13231_9_gram59_checked : box13231_9_gram59.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram59_run (by decide +kernel)

def box13231_9_gram57 : Tree 12 := .split 6 0x723042107584b04370434031 4 7 (-80868917907517) box13231_9_gram58 box13231_9_gram59
private theorem box13231_9_gram57_checked : box13231_9_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram57_run box13231_9_gram57_left_eq box13231_9_gram57_right_eq box13231_9_gram58_checked box13231_9_gram59_checked

private def box13231_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram56_right.bind (run row13231Orientation.signs 32 0xa29692a4a2b3b253423132402130a320a2964296423192b03240213092a6b0749074b253b243b0437043423140313240a2304310a0b4a374b074b043704390414231403132402130431070838043403132404310421042b384734031))).map Grid.toRows)
private def box13231_9_gram60_run0 : Option (Grid 12) := box13231_9_gram60_run0Rows.map Grid.ofRows
private theorem box13231_9_gram60_run0_eq : (box13231_9_gram56_right.bind (run row13231Orientation.signs 32 0xa29692a4a2b3b253423132402130a320a2964296423192b03240213092a6b0749074b253b243b0437043423140313240a2304310a0b4a374b074b043704390414231403132402130431070838043403132404310421042b384734031)) = box13231_9_gram60_run0 := by decide +kernel

private def box13231_9_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram60_run0.bind (run row13231Orientation.signs 14 0xa29692a4a2b3b253423132402130a320a2964296423192b032402130))).map Grid.toRows)
private def box13231_9_gram60_run32 : Option (Grid 12) := box13231_9_gram60_run32Rows.map Grid.ofRows
private theorem box13231_9_gram60_run32_eq : (box13231_9_gram60_run0.bind (run row13231Orientation.signs 14 0xa29692a4a2b3b253423132402130a320a2964296423192b032402130)) = box13231_9_gram60_run32 := by decide +kernel

private theorem box13231_9_gram60_run : box13231_9_gram56_right.bind (run row13231Orientation.signs 46 0xa29692a4a2b3b253423132402130a320a2964296423192b03240213092a6b0749074b253b243b0437043423140313240a2304310a0b4a374b074b043704390414231403132402130431070838043403132404310421042b384734031) = box13231_9_gram60_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0xa29692a4a2b3b253423132402130a320a2964296423192b03240213092a6b0749074b253b243b0437043423140313240a2304310a0b4a374b074b043704390414231403132402130431070838043403132404310421042b384734031 box13231_9_gram60_run0_eq (box13231_9_gram60_run32_eq)

def box13231_9_gram60 : Tree 12 := .close 46 0xa29692a4a2b3b253423132402130a320a2964296423192b03240213092a6b0749074b253b243b0437043423140313240a2304310a0b4a374b074b043704390414231403132402130431070838043403132404310421042b384734031
private theorem box13231_9_gram60_checked : box13231_9_gram60.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram60_run (by decide +kernel)

def box13231_9_gram56 : Tree 12 := .split 5 0xb041a974a9b7b1a7ba74 3 4 (90892233129131) box13231_9_gram57 box13231_9_gram60
private theorem box13231_9_gram56_checked : box13231_9_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram56_run box13231_9_gram56_left_eq box13231_9_gram56_right_eq box13231_9_gram57_checked box13231_9_gram60_checked

def box13231_9_gram46 : Tree 12 := .split 0 0x0 4 7 (-92379220116637) box13231_9_gram47 box13231_9_gram56
theorem box13231_9_gram46_checked : box13231_9_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram46_run box13231_9_gram46_left_eq box13231_9_gram46_right_eq box13231_9_gram47_checked box13231_9_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
