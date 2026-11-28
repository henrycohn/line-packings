module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds

/-! # Gram checks for row 23791 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram3_left.bind (run row23791Orientation.signs 2 0x60525021))).map Grid.toRows)
private def box23791_15_gram4_run0 : Option (Grid 12) := box23791_15_gram4_run0Rows.map Grid.ofRows
private theorem box23791_15_gram4_run0_eq : (box23791_15_gram3_left.bind (run row23791Orientation.signs 2 0x60525021)) = box23791_15_gram4_run0 := by decide +kernel

private theorem box23791_15_gram4_run : box23791_15_gram3_left.bind (run row23791Orientation.signs 2 0x60525021) = box23791_15_gram4_run0 :=
  box23791_15_gram4_run0_eq

private def box23791_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram4_run0 0 0 0 7 (107347020337153) false).map Grid.toRows)
private def box23791_15_gram4_left : Option (Grid 12) := box23791_15_gram4_leftRows.map Grid.ofRows
private theorem box23791_15_gram4_left_eq : splitChild? row23791Orientation.signs box23791_15_gram4_run0 0 0 0 7 (107347020337153) false = box23791_15_gram4_left := by decide +kernel

private def box23791_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram4_run0 0 0 0 7 (107347020337153) true).map Grid.toRows)
private def box23791_15_gram4_right : Option (Grid 12) := box23791_15_gram4_rightRows.map Grid.ofRows
private theorem box23791_15_gram4_right_eq : splitChild? row23791Orientation.signs box23791_15_gram4_run0 0 0 0 7 (107347020337153) true = box23791_15_gram4_right := by decide +kernel

private def box23791_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram4_left.bind (run row23791Orientation.signs 1 0x8072))).map Grid.toRows)
private def box23791_15_gram5_run0 : Option (Grid 12) := box23791_15_gram5_run0Rows.map Grid.ofRows
private theorem box23791_15_gram5_run0_eq : (box23791_15_gram4_left.bind (run row23791Orientation.signs 1 0x8072)) = box23791_15_gram5_run0 := by decide +kernel

private theorem box23791_15_gram5_run : box23791_15_gram4_left.bind (run row23791Orientation.signs 1 0x8072) = box23791_15_gram5_run0 :=
  box23791_15_gram5_run0_eq

private def box23791_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram5_run0 0 0 1 2 (76771249129889) false).map Grid.toRows)
private def box23791_15_gram5_left : Option (Grid 12) := box23791_15_gram5_leftRows.map Grid.ofRows
private theorem box23791_15_gram5_left_eq : splitChild? row23791Orientation.signs box23791_15_gram5_run0 0 0 1 2 (76771249129889) false = box23791_15_gram5_left := by decide +kernel

private def box23791_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram5_run0 0 0 1 2 (76771249129889) true).map Grid.toRows)
private def box23791_15_gram5_right : Option (Grid 12) := box23791_15_gram5_rightRows.map Grid.ofRows
private theorem box23791_15_gram5_right_eq : splitChild? row23791Orientation.signs box23791_15_gram5_run0 0 0 1 2 (76771249129889) true = box23791_15_gram5_right := by decide +kernel

private def box23791_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram5_left.bind (run row23791Orientation.signs 32 0xa673a692a391a281a671923176217321a89071a991a7a297a89682969186a376a176a07671a4819392839863a692a182a872a072976291627162923174802160872076206310a29782969186a89381939283986397626052826180619231842180215021216076207320631091868193986391636352605232515321502191602160712061204210))).map Grid.toRows)
private def box23791_15_gram6_run0 : Option (Grid 12) := box23791_15_gram6_run0Rows.map Grid.ofRows
private theorem box23791_15_gram6_run0_eq : (box23791_15_gram5_left.bind (run row23791Orientation.signs 32 0xa673a692a391a281a671923176217321a89071a991a7a297a89682969186a376a176a07671a4819392839863a692a182a872a072976291627162923174802160872076206310a29782969186a89381939283986397626052826180619231842180215021216076207320631091868193986391636352605232515321502191602160712061204210)) = box23791_15_gram6_run0 := by decide +kernel

private def box23791_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram6_run0.bind (run row23791Orientation.signs 32 0xa673a692a391a281a671923176217321a89071a991a7a297a89682969186a376a176a07671a4819392839863a692a182a872a072976291627162923174802160872076206310a297))).map Grid.toRows)
private def box23791_15_gram6_run32 : Option (Grid 12) := box23791_15_gram6_run32Rows.map Grid.ofRows
private theorem box23791_15_gram6_run32_eq : (box23791_15_gram6_run0.bind (run row23791Orientation.signs 32 0xa673a692a391a281a671923176217321a89071a991a7a297a89682969186a376a176a07671a4819392839863a692a182a872a072976291627162923174802160872076206310a297)) = box23791_15_gram6_run32 := by decide +kernel

private def box23791_15_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram6_run32.bind (run row23791Orientation.signs 4 0xa673a692a391a281))).map Grid.toRows)
private def box23791_15_gram6_run64 : Option (Grid 12) := box23791_15_gram6_run64Rows.map Grid.ofRows
private theorem box23791_15_gram6_run64_eq : (box23791_15_gram6_run32.bind (run row23791Orientation.signs 4 0xa673a692a391a281)) = box23791_15_gram6_run64 := by decide +kernel

private theorem box23791_15_gram6_run : box23791_15_gram5_left.bind (run row23791Orientation.signs 68 0xa673a692a391a281a671923176217321a89071a991a7a297a89682969186a376a176a07671a4819392839863a692a182a872a072976291627162923174802160872076206310a29782969186a89381939283986397626052826180619231842180215021216076207320631091868193986391636352605232515321502191602160712061204210) = box23791_15_gram6_run64 :=
  run_from_eq row23791Orientation.signs 32 36 0xa673a692a391a281a671923176217321a89071a991a7a297a89682969186a376a176a07671a4819392839863a692a182a872a072976291627162923174802160872076206310a29782969186a89381939283986397626052826180619231842180215021216076207320631091868193986391636352605232515321502191602160712061204210 box23791_15_gram6_run0_eq (run_from_eq row23791Orientation.signs 32 4 0xa673a692a391a281a671923176217321a89071a991a7a297a89682969186a376a176a07671a4819392839863a692a182a872a072976291627162923174802160872076206310a297 box23791_15_gram6_run32_eq (box23791_15_gram6_run64_eq))

def box23791_15_gram6 : Tree 12 := .close 68 0xa673a692a391a281a671923176217321a89071a991a7a297a89682969186a376a176a07671a4819392839863a692a182a872a072976291627162923174802160872076206310a29782969186a89381939283986397626052826180619231842180215021216076207320631091868193986391636352605232515321502191602160712061204210
private theorem box23791_15_gram6_checked : box23791_15_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram6_run (by decide +kernel)

private def box23791_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram5_right.bind (run row23791Orientation.signs 32 0x916281327681438192318421958691869283908373827182916285328261806142519231916275328132826191869283986381325481856182616321635261526052813253215021732071203210))).map Grid.toRows)
private def box23791_15_gram7_run0 : Option (Grid 12) := box23791_15_gram7_run0Rows.map Grid.ofRows
private theorem box23791_15_gram7_run0_eq : (box23791_15_gram5_right.bind (run row23791Orientation.signs 32 0x916281327681438192318421958691869283908373827182916285328261806142519231916275328132826191869283986381325481856182616321635261526052813253215021732071203210)) = box23791_15_gram7_run0 := by decide +kernel

private def box23791_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram7_run0.bind (run row23791Orientation.signs 7 0x9162813276814381923184219586))).map Grid.toRows)
private def box23791_15_gram7_run32 : Option (Grid 12) := box23791_15_gram7_run32Rows.map Grid.ofRows
private theorem box23791_15_gram7_run32_eq : (box23791_15_gram7_run0.bind (run row23791Orientation.signs 7 0x9162813276814381923184219586)) = box23791_15_gram7_run32 := by decide +kernel

private theorem box23791_15_gram7_run : box23791_15_gram5_right.bind (run row23791Orientation.signs 39 0x916281327681438192318421958691869283908373827182916285328261806142519231916275328132826191869283986381325481856182616321635261526052813253215021732071203210) = box23791_15_gram7_run32 :=
  run_from_eq row23791Orientation.signs 32 7 0x916281327681438192318421958691869283908373827182916285328261806142519231916275328132826191869283986381325481856182616321635261526052813253215021732071203210 box23791_15_gram7_run0_eq (box23791_15_gram7_run32_eq)

private def box23791_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram7_run32 0 0 0 7 (97111850864543) false).map Grid.toRows)
private def box23791_15_gram7_left : Option (Grid 12) := box23791_15_gram7_leftRows.map Grid.ofRows
private theorem box23791_15_gram7_left_eq : splitChild? row23791Orientation.signs box23791_15_gram7_run32 0 0 0 7 (97111850864543) false = box23791_15_gram7_left := by decide +kernel

private def box23791_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram7_run32 0 0 0 7 (97111850864543) true).map Grid.toRows)
private def box23791_15_gram7_right : Option (Grid 12) := box23791_15_gram7_rightRows.map Grid.ofRows
private theorem box23791_15_gram7_right_eq : splitChild? row23791Orientation.signs box23791_15_gram7_run32 0 0 0 7 (97111850864543) true = box23791_15_gram7_right := by decide +kernel

private def box23791_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram7_left.bind (run row23791Orientation.signs 32 0xa287a896a296a693a872a671a241a176a37571a474324251a5414321a697a176427374325432432197608720a697427380727562743276814281437174514351425192317480547097608720762073207120))).map Grid.toRows)
private def box23791_15_gram8_run0 : Option (Grid 12) := box23791_15_gram8_run0Rows.map Grid.ofRows
private theorem box23791_15_gram8_run0_eq : (box23791_15_gram7_left.bind (run row23791Orientation.signs 32 0xa287a896a296a693a872a671a241a176a37571a474324251a5414321a697a176427374325432432197608720a697427380727562743276814281437174514351425192317480547097608720762073207120)) = box23791_15_gram8_run0 := by decide +kernel

private def box23791_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram8_run0.bind (run row23791Orientation.signs 9 0xa287a896a296a693a872a671a241a176a375))).map Grid.toRows)
private def box23791_15_gram8_run32 : Option (Grid 12) := box23791_15_gram8_run32Rows.map Grid.ofRows
private theorem box23791_15_gram8_run32_eq : (box23791_15_gram8_run0.bind (run row23791Orientation.signs 9 0xa287a896a296a693a872a671a241a176a375)) = box23791_15_gram8_run32 := by decide +kernel

private theorem box23791_15_gram8_run : box23791_15_gram7_left.bind (run row23791Orientation.signs 41 0xa287a896a296a693a872a671a241a176a37571a474324251a5414321a697a176427374325432432197608720a697427380727562743276814281437174514351425192317480547097608720762073207120) = box23791_15_gram8_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0xa287a896a296a693a872a671a241a176a37571a474324251a5414321a697a176427374325432432197608720a697427380727562743276814281437174514351425192317480547097608720762073207120 box23791_15_gram8_run0_eq (box23791_15_gram8_run32_eq)

def box23791_15_gram8 : Tree 12 := .close 41 0xa287a896a296a693a872a671a241a176a37571a474324251a5414321a697a176427374325432432197608720a697427380727562743276814281437174514351425192317480547097608720762073207120
private theorem box23791_15_gram8_checked : box23791_15_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram8_run (by decide +kernel)

private def box23791_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram7_right.bind (run row23791Orientation.signs 5 0x54814281748087617620))).map Grid.toRows)
private def box23791_15_gram9_run0 : Option (Grid 12) := box23791_15_gram9_run0Rows.map Grid.ofRows
private theorem box23791_15_gram9_run0_eq : (box23791_15_gram7_right.bind (run row23791Orientation.signs 5 0x54814281748087617620)) = box23791_15_gram9_run0 := by decide +kernel

private theorem box23791_15_gram9_run : box23791_15_gram7_right.bind (run row23791Orientation.signs 5 0x54814281748087617620) = box23791_15_gram9_run0 :=
  box23791_15_gram9_run0_eq

private def box23791_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram9_run0 0 0 1 2 (83096792767235) false).map Grid.toRows)
private def box23791_15_gram9_left : Option (Grid 12) := box23791_15_gram9_leftRows.map Grid.ofRows
private theorem box23791_15_gram9_left_eq : splitChild? row23791Orientation.signs box23791_15_gram9_run0 0 0 1 2 (83096792767235) false = box23791_15_gram9_left := by decide +kernel

private def box23791_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram9_run0 0 0 1 2 (83096792767235) true).map Grid.toRows)
private def box23791_15_gram9_right : Option (Grid 12) := box23791_15_gram9_rightRows.map Grid.ofRows
private theorem box23791_15_gram9_right_eq : splitChild? row23791Orientation.signs box23791_15_gram9_run0 0 0 1 2 (83096792767235) true = box23791_15_gram9_right := by decide +kernel

private def box23791_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram9_left.bind (run row23791Orientation.signs 32 0xa76276a1a281a871a671a861a690a297a176a076a87571a4a893a593a193a692a582a872a372a07297627432a841a541a24192318521842154214321a297a1769283908342739863a692738297629162813282618061425154319231632143217620a2979186928342739863975374539162635261526052753281324371a0718261923187216321532143215021732071203210))).map Grid.toRows)
private def box23791_15_gram10_run0 : Option (Grid 12) := box23791_15_gram10_run0Rows.map Grid.ofRows
private theorem box23791_15_gram10_run0_eq : (box23791_15_gram9_left.bind (run row23791Orientation.signs 32 0xa76276a1a281a871a671a861a690a297a176a076a87571a4a893a593a193a692a582a872a372a07297627432a841a541a24192318521842154214321a297a1769283908342739863a692738297629162813282618061425154319231632143217620a2979186928342739863975374539162635261526052753281324371a0718261923187216321532143215021732071203210)) = box23791_15_gram10_run0 := by decide +kernel

private def box23791_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram10_run0.bind (run row23791Orientation.signs 32 0xa76276a1a281a871a671a861a690a297a176a076a87571a4a893a593a193a692a582a872a372a07297627432a841a541a24192318521842154214321a297a1769283908342739863a69273829762916281328261))).map Grid.toRows)
private def box23791_15_gram10_run32 : Option (Grid 12) := box23791_15_gram10_run32Rows.map Grid.ofRows
private theorem box23791_15_gram10_run32_eq : (box23791_15_gram10_run0.bind (run row23791Orientation.signs 32 0xa76276a1a281a871a671a861a690a297a176a076a87571a4a893a593a193a692a582a872a372a07297627432a841a541a24192318521842154214321a297a1769283908342739863a69273829762916281328261)) = box23791_15_gram10_run32 := by decide +kernel

private def box23791_15_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram10_run32.bind (run row23791Orientation.signs 10 0xa76276a1a281a871a671a861a690a297a176a076))).map Grid.toRows)
private def box23791_15_gram10_run64 : Option (Grid 12) := box23791_15_gram10_run64Rows.map Grid.ofRows
private theorem box23791_15_gram10_run64_eq : (box23791_15_gram10_run32.bind (run row23791Orientation.signs 10 0xa76276a1a281a871a671a861a690a297a176a076)) = box23791_15_gram10_run64 := by decide +kernel

private theorem box23791_15_gram10_run : box23791_15_gram9_left.bind (run row23791Orientation.signs 74 0xa76276a1a281a871a671a861a690a297a176a076a87571a4a893a593a193a692a582a872a372a07297627432a841a541a24192318521842154214321a297a1769283908342739863a692738297629162813282618061425154319231632143217620a2979186928342739863975374539162635261526052753281324371a0718261923187216321532143215021732071203210) = box23791_15_gram10_run64 :=
  run_from_eq row23791Orientation.signs 32 42 0xa76276a1a281a871a671a861a690a297a176a076a87571a4a893a593a193a692a582a872a372a07297627432a841a541a24192318521842154214321a297a1769283908342739863a692738297629162813282618061425154319231632143217620a2979186928342739863975374539162635261526052753281324371a0718261923187216321532143215021732071203210 box23791_15_gram10_run0_eq (run_from_eq row23791Orientation.signs 32 10 0xa76276a1a281a871a671a861a690a297a176a076a87571a4a893a593a193a692a582a872a372a07297627432a841a541a24192318521842154214321a297a1769283908342739863a69273829762916281328261 box23791_15_gram10_run32_eq (box23791_15_gram10_run64_eq))

def box23791_15_gram10 : Tree 12 := .close 74 0xa76276a1a281a871a671a861a690a297a176a076a87571a4a893a593a193a692a582a872a372a07297627432a841a541a24192318521842154214321a297a1769283908342739863a692738297629162813282618061425154319231632143217620a2979186928342739863975374539162635261526052753281324371a0718261923187216321532143215021732071203210
private theorem box23791_15_gram10_checked : box23791_15_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram10_run (by decide +kernel)

private def box23791_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram9_right.bind (run row23791Orientation.signs 32 0xa396a376a693a372a3917681a671a24191a7a2979186a176928342739863a6927382718297627432813276818261425154319231632143217620a29791869283427398639753738263526152605275327432813243718261435153215021732071203210))).map Grid.toRows)
private def box23791_15_gram11_run0 : Option (Grid 12) := box23791_15_gram11_run0Rows.map Grid.ofRows
private theorem box23791_15_gram11_run0_eq : (box23791_15_gram9_right.bind (run row23791Orientation.signs 32 0xa396a376a693a372a3917681a671a24191a7a2979186a176928342739863a6927382718297627432813276818261425154319231632143217620a29791869283427398639753738263526152605275327432813243718261435153215021732071203210)) = box23791_15_gram11_run0 := by decide +kernel

private def box23791_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram11_run0.bind (run row23791Orientation.signs 18 0xa396a376a693a372a3917681a671a24191a7a2979186a176928342739863a69273827182))).map Grid.toRows)
private def box23791_15_gram11_run32 : Option (Grid 12) := box23791_15_gram11_run32Rows.map Grid.ofRows
private theorem box23791_15_gram11_run32_eq : (box23791_15_gram11_run0.bind (run row23791Orientation.signs 18 0xa396a376a693a372a3917681a671a24191a7a2979186a176928342739863a69273827182)) = box23791_15_gram11_run32 := by decide +kernel

private theorem box23791_15_gram11_run : box23791_15_gram9_right.bind (run row23791Orientation.signs 50 0xa396a376a693a372a3917681a671a24191a7a2979186a176928342739863a6927382718297627432813276818261425154319231632143217620a29791869283427398639753738263526152605275327432813243718261435153215021732071203210) = box23791_15_gram11_run32 :=
  run_from_eq row23791Orientation.signs 32 18 0xa396a376a693a372a3917681a671a24191a7a2979186a176928342739863a6927382718297627432813276818261425154319231632143217620a29791869283427398639753738263526152605275327432813243718261435153215021732071203210 box23791_15_gram11_run0_eq (box23791_15_gram11_run32_eq)

def box23791_15_gram11 : Tree 12 := .close 50 0xa396a376a693a372a3917681a671a24191a7a2979186a176928342739863a6927382718297627432813276818261425154319231632143217620a29791869283427398639753738263526152605275327432813243718261435153215021732071203210
private theorem box23791_15_gram11_checked : box23791_15_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram11_run (by decide +kernel)

def box23791_15_gram9 : Tree 12 := .split 5 0x54814281748087617620 1 2 (83096792767235) box23791_15_gram10 box23791_15_gram11
private theorem box23791_15_gram9_checked : box23791_15_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram9_run box23791_15_gram9_left_eq box23791_15_gram9_right_eq box23791_15_gram10_checked box23791_15_gram11_checked

def box23791_15_gram7 : Tree 12 := .split 39 0x916281327681438192318421958691869283908373827182916285328261806142519231916275328132826191869283986381325481856182616321635261526052813253215021732071203210 0 7 (97111850864543) box23791_15_gram8 box23791_15_gram9
private theorem box23791_15_gram7_checked : box23791_15_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram7_run box23791_15_gram7_left_eq box23791_15_gram7_right_eq box23791_15_gram8_checked box23791_15_gram9_checked

def box23791_15_gram5 : Tree 12 := .split 1 0x8072 1 2 (76771249129889) box23791_15_gram6 box23791_15_gram7
private theorem box23791_15_gram5_checked : box23791_15_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram5_run box23791_15_gram5_left_eq box23791_15_gram5_right_eq box23791_15_gram6_checked box23791_15_gram7_checked

private theorem box23791_15_gram12_run : box23791_15_gram4_right.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram4_right :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram4_right

private def box23791_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram4_right 0 0 1 2 (76771249129889) false).map Grid.toRows)
private def box23791_15_gram12_left : Option (Grid 12) := box23791_15_gram12_leftRows.map Grid.ofRows
private theorem box23791_15_gram12_left_eq : splitChild? row23791Orientation.signs box23791_15_gram4_right 0 0 1 2 (76771249129889) false = box23791_15_gram12_left := by decide +kernel

private def box23791_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram4_right 0 0 1 2 (76771249129889) true).map Grid.toRows)
private def box23791_15_gram12_right : Option (Grid 12) := box23791_15_gram12_rightRows.map Grid.ofRows
private theorem box23791_15_gram12_right_eq : splitChild? row23791Orientation.signs box23791_15_gram4_right 0 0 1 2 (76771249129889) true = box23791_15_gram12_right := by decide +kernel

private def box23791_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram12_left.bind (run row23791Orientation.signs 32 0xa692a297976092839083806192318296819391629283986360529231502121607620631082969186819398639162605292315021216063109162605292315021216032516021916021606120))).map Grid.toRows)
private def box23791_15_gram13_run0 : Option (Grid 12) := box23791_15_gram13_run0Rows.map Grid.ofRows
private theorem box23791_15_gram13_run0_eq : (box23791_15_gram12_left.bind (run row23791Orientation.signs 32 0xa692a297976092839083806192318296819391629283986360529231502121607620631082969186819398639162605292315021216063109162605292315021216032516021916021606120)) = box23791_15_gram13_run0 := by decide +kernel

private def box23791_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram13_run0.bind (run row23791Orientation.signs 6 0xa692a2979760928390838061))).map Grid.toRows)
private def box23791_15_gram13_run32 : Option (Grid 12) := box23791_15_gram13_run32Rows.map Grid.ofRows
private theorem box23791_15_gram13_run32_eq : (box23791_15_gram13_run0.bind (run row23791Orientation.signs 6 0xa692a2979760928390838061)) = box23791_15_gram13_run32 := by decide +kernel

private theorem box23791_15_gram13_run : box23791_15_gram12_left.bind (run row23791Orientation.signs 38 0xa692a297976092839083806192318296819391629283986360529231502121607620631082969186819398639162605292315021216063109162605292315021216032516021916021606120) = box23791_15_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 6 0xa692a297976092839083806192318296819391629283986360529231502121607620631082969186819398639162605292315021216063109162605292315021216032516021916021606120 box23791_15_gram13_run0_eq (box23791_15_gram13_run32_eq)

private def box23791_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram13_run32 0 0 0 7 (117582189809763) false).map Grid.toRows)
private def box23791_15_gram13_left : Option (Grid 12) := box23791_15_gram13_leftRows.map Grid.ofRows
private theorem box23791_15_gram13_left_eq : splitChild? row23791Orientation.signs box23791_15_gram13_run32 0 0 0 7 (117582189809763) false = box23791_15_gram13_left := by decide +kernel

private def box23791_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram13_run32 0 0 0 7 (117582189809763) true).map Grid.toRows)
private def box23791_15_gram13_right : Option (Grid 12) := box23791_15_gram13_rightRows.map Grid.ofRows
private theorem box23791_15_gram13_right_eq : splitChild? row23791Orientation.signs box23791_15_gram13_run32 0 0 0 7 (117582189809763) true = box23791_15_gram13_right := by decide +kernel

private def box23791_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram13_left.bind (run row23791Orientation.signs 9 0xa297a287a896a296a6718761976071607620))).map Grid.toRows)
private def box23791_15_gram14_run0 : Option (Grid 12) := box23791_15_gram14_run0Rows.map Grid.ofRows
private theorem box23791_15_gram14_run0_eq : (box23791_15_gram13_left.bind (run row23791Orientation.signs 9 0xa297a287a896a296a6718761976071607620)) = box23791_15_gram14_run0 := by decide +kernel

private theorem box23791_15_gram14_run : box23791_15_gram13_left.bind (run row23791Orientation.signs 9 0xa297a287a896a296a6718761976071607620) = box23791_15_gram14_run0 :=
  box23791_15_gram14_run0_eq

def box23791_15_gram14 : Tree 12 := .close 9 0xa297a287a896a296a6718761976071607620
private theorem box23791_15_gram14_checked : box23791_15_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram14_run (by decide +kernel)

private def box23791_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram13_right.bind (run row23791Orientation.signs 5 0x92a7a296a67171607620))).map Grid.toRows)
private def box23791_15_gram15_run0 : Option (Grid 12) := box23791_15_gram15_run0Rows.map Grid.ofRows
private theorem box23791_15_gram15_run0_eq : (box23791_15_gram13_right.bind (run row23791Orientation.signs 5 0x92a7a296a67171607620)) = box23791_15_gram15_run0 := by decide +kernel

private theorem box23791_15_gram15_run : box23791_15_gram13_right.bind (run row23791Orientation.signs 5 0x92a7a296a67171607620) = box23791_15_gram15_run0 :=
  box23791_15_gram15_run0_eq

def box23791_15_gram15 : Tree 12 := .close 5 0x92a7a296a67171607620
private theorem box23791_15_gram15_checked : box23791_15_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram15_run (by decide +kernel)

def box23791_15_gram13 : Tree 12 := .split 38 0xa692a297976092839083806192318296819391629283986360529231502121607620631082969186819398639162605292315021216063109162605292315021216032516021916021606120 0 7 (117582189809763) box23791_15_gram14 box23791_15_gram15
private theorem box23791_15_gram13_checked : box23791_15_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram13_run box23791_15_gram13_left_eq box23791_15_gram13_right_eq box23791_15_gram14_checked box23791_15_gram15_checked

private def box23791_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram12_right.bind (run row23791Orientation.signs 15 0x642181326481548182614251853281325481826161526052853250213210))).map Grid.toRows)
private def box23791_15_gram16_run0 : Option (Grid 12) := box23791_15_gram16_run0Rows.map Grid.ofRows
private theorem box23791_15_gram16_run0_eq : (box23791_15_gram12_right.bind (run row23791Orientation.signs 15 0x642181326481548182614251853281325481826161526052853250213210)) = box23791_15_gram16_run0 := by decide +kernel

private theorem box23791_15_gram16_run : box23791_15_gram12_right.bind (run row23791Orientation.signs 15 0x642181326481548182614251853281325481826161526052853250213210) = box23791_15_gram16_run0 :=
  box23791_15_gram16_run0_eq

private def box23791_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram16_run0 0 0 0 7 (117582189809763) false).map Grid.toRows)
private def box23791_15_gram16_left : Option (Grid 12) := box23791_15_gram16_leftRows.map Grid.ofRows
private theorem box23791_15_gram16_left_eq : splitChild? row23791Orientation.signs box23791_15_gram16_run0 0 0 0 7 (117582189809763) false = box23791_15_gram16_left := by decide +kernel

private def box23791_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram16_run0 0 0 0 7 (117582189809763) true).map Grid.toRows)
private def box23791_15_gram16_right : Option (Grid 12) := box23791_15_gram16_rightRows.map Grid.ofRows
private theorem box23791_15_gram16_right_eq : splitChild? row23791Orientation.signs box23791_15_gram16_run0 0 0 0 7 (117582189809763) true = box23791_15_gram16_right := by decide +kernel

private def box23791_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram16_left.bind (run row23791Orientation.signs 4 0x7532746076207320))).map Grid.toRows)
private def box23791_15_gram17_run0 : Option (Grid 12) := box23791_15_gram17_run0Rows.map Grid.ofRows
private theorem box23791_15_gram17_run0_eq : (box23791_15_gram16_left.bind (run row23791Orientation.signs 4 0x7532746076207320)) = box23791_15_gram17_run0 := by decide +kernel

private theorem box23791_15_gram17_run : box23791_15_gram16_left.bind (run row23791Orientation.signs 4 0x7532746076207320) = box23791_15_gram17_run0 :=
  box23791_15_gram17_run0_eq

private def box23791_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram17_run0 0 0 1 2 (83096792767235) false).map Grid.toRows)
private def box23791_15_gram17_left : Option (Grid 12) := box23791_15_gram17_leftRows.map Grid.ofRows
private theorem box23791_15_gram17_left_eq : splitChild? row23791Orientation.signs box23791_15_gram17_run0 0 0 1 2 (83096792767235) false = box23791_15_gram17_left := by decide +kernel

private def box23791_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram17_run0 0 0 1 2 (83096792767235) true).map Grid.toRows)
private def box23791_15_gram17_right : Option (Grid 12) := box23791_15_gram17_rightRows.map Grid.ofRows
private theorem box23791_15_gram17_right_eq : splitChild? row23791Orientation.signs box23791_15_gram17_run0 0 0 1 2 (83096792767235) true = box23791_15_gram17_right := by decide +kernel

private def box23791_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram17_left.bind (run row23791Orientation.signs 22 0x92a7a297a29692839762a671826192319186a176986381328261632176206352615260528132502171203210))).map Grid.toRows)
private def box23791_15_gram18_run0 : Option (Grid 12) := box23791_15_gram18_run0Rows.map Grid.ofRows
private theorem box23791_15_gram18_run0_eq : (box23791_15_gram17_left.bind (run row23791Orientation.signs 22 0x92a7a297a29692839762a671826192319186a176986381328261632176206352615260528132502171203210)) = box23791_15_gram18_run0 := by decide +kernel

private theorem box23791_15_gram18_run : box23791_15_gram17_left.bind (run row23791Orientation.signs 22 0x92a7a297a29692839762a671826192319186a176986381328261632176206352615260528132502171203210) = box23791_15_gram18_run0 :=
  box23791_15_gram18_run0_eq

def box23791_15_gram18 : Tree 12 := .close 22 0x92a7a297a29692839762a671826192319186a176986381328261632176206352615260528132502171203210
private theorem box23791_15_gram18_checked : box23791_15_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram18_run (by decide +kernel)

private def box23791_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram17_right.bind (run row23791Orientation.signs 32 0x32a7a287a896a396a296a671a176a693a391a375a541a176a6929231a29797629162546192319186928398639162813264718261745192316321762091869283986363526152605275328132648154818471826174518721852173215321502171203210))).map Grid.toRows)
private def box23791_15_gram19_run0 : Option (Grid 12) := box23791_15_gram19_run0Rows.map Grid.ofRows
private theorem box23791_15_gram19_run0_eq : (box23791_15_gram17_right.bind (run row23791Orientation.signs 32 0x32a7a287a896a396a296a671a176a693a391a375a541a176a6929231a29797629162546192319186928398639162813264718261745192316321762091869283986363526152605275328132648154818471826174518721852173215321502171203210)) = box23791_15_gram19_run0 := by decide +kernel

private def box23791_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram19_run0.bind (run row23791Orientation.signs 18 0x32a7a287a896a396a296a671a176a693a391a375a541a176a6929231a297976291625461))).map Grid.toRows)
private def box23791_15_gram19_run32 : Option (Grid 12) := box23791_15_gram19_run32Rows.map Grid.ofRows
private theorem box23791_15_gram19_run32_eq : (box23791_15_gram19_run0.bind (run row23791Orientation.signs 18 0x32a7a287a896a396a296a671a176a693a391a375a541a176a6929231a297976291625461)) = box23791_15_gram19_run32 := by decide +kernel

private theorem box23791_15_gram19_run : box23791_15_gram17_right.bind (run row23791Orientation.signs 50 0x32a7a287a896a396a296a671a176a693a391a375a541a176a6929231a29797629162546192319186928398639162813264718261745192316321762091869283986363526152605275328132648154818471826174518721852173215321502171203210) = box23791_15_gram19_run32 :=
  run_from_eq row23791Orientation.signs 32 18 0x32a7a287a896a396a296a671a176a693a391a375a541a176a6929231a29797629162546192319186928398639162813264718261745192316321762091869283986363526152605275328132648154818471826174518721852173215321502171203210 box23791_15_gram19_run0_eq (box23791_15_gram19_run32_eq)

def box23791_15_gram19 : Tree 12 := .close 50 0x32a7a287a896a396a296a671a176a693a391a375a541a176a6929231a29797629162546192319186928398639162813264718261745192316321762091869283986363526152605275328132648154818471826174518721852173215321502171203210
private theorem box23791_15_gram19_checked : box23791_15_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram19_run (by decide +kernel)

def box23791_15_gram17 : Tree 12 := .split 4 0x7532746076207320 1 2 (83096792767235) box23791_15_gram18 box23791_15_gram19
private theorem box23791_15_gram17_checked : box23791_15_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram17_run box23791_15_gram17_left_eq box23791_15_gram17_right_eq box23791_15_gram18_checked box23791_15_gram19_checked

private def box23791_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram16_right.bind (run row23791Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23791_15_gram20_run0 : Option (Grid 12) := box23791_15_gram20_run0Rows.map Grid.ofRows
private theorem box23791_15_gram20_run0_eq : (box23791_15_gram16_right.bind (run row23791Orientation.signs 1 0x7620)) = box23791_15_gram20_run0 := by decide +kernel

private theorem box23791_15_gram20_run : box23791_15_gram16_right.bind (run row23791Orientation.signs 1 0x7620) = box23791_15_gram20_run0 :=
  box23791_15_gram20_run0_eq

private def box23791_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram20_run0 0 0 1 2 (83096792767235) false).map Grid.toRows)
private def box23791_15_gram20_left : Option (Grid 12) := box23791_15_gram20_leftRows.map Grid.ofRows
private theorem box23791_15_gram20_left_eq : splitChild? row23791Orientation.signs box23791_15_gram20_run0 0 0 1 2 (83096792767235) false = box23791_15_gram20_left := by decide +kernel

private def box23791_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram20_run0 0 0 1 2 (83096792767235) true).map Grid.toRows)
private def box23791_15_gram20_right : Option (Grid 12) := box23791_15_gram20_rightRows.map Grid.ofRows
private theorem box23791_15_gram20_right_eq : splitChild? row23791Orientation.signs box23791_15_gram20_run0 0 0 1 2 (83096792767235) true = box23791_15_gram20_right := by decide +kernel

private def box23791_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram20_left.bind (run row23791Orientation.signs 28 0xa693a672a37276a9a396a2969753a67192316321762095869186a17698636352615260528532753281328261762173215321502171203210))).map Grid.toRows)
private def box23791_15_gram21_run0 : Option (Grid 12) := box23791_15_gram21_run0Rows.map Grid.ofRows
private theorem box23791_15_gram21_run0_eq : (box23791_15_gram20_left.bind (run row23791Orientation.signs 28 0xa693a672a37276a9a396a2969753a67192316321762095869186a17698636352615260528532753281328261762173215321502171203210)) = box23791_15_gram21_run0 := by decide +kernel

private theorem box23791_15_gram21_run : box23791_15_gram20_left.bind (run row23791Orientation.signs 28 0xa693a672a37276a9a396a2969753a67192316321762095869186a17698636352615260528532753281328261762173215321502171203210) = box23791_15_gram21_run0 :=
  box23791_15_gram21_run0_eq

def box23791_15_gram21 : Tree 12 := .close 28 0xa693a672a37276a9a396a2969753a67192316321762095869186a17698636352615260528532753281328261762173215321502171203210
private theorem box23791_15_gram21_checked : box23791_15_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram21_run (by decide +kernel)

private def box23791_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram20_right.bind (run row23791Orientation.signs 26 0x958692838261923185219186a1769863916281328261923163217620918692839863635261526052813282615321502171203210))).map Grid.toRows)
private def box23791_15_gram22_run0 : Option (Grid 12) := box23791_15_gram22_run0Rows.map Grid.ofRows
private theorem box23791_15_gram22_run0_eq : (box23791_15_gram20_right.bind (run row23791Orientation.signs 26 0x958692838261923185219186a1769863916281328261923163217620918692839863635261526052813282615321502171203210)) = box23791_15_gram22_run0 := by decide +kernel

private theorem box23791_15_gram22_run : box23791_15_gram20_right.bind (run row23791Orientation.signs 26 0x958692838261923185219186a1769863916281328261923163217620918692839863635261526052813282615321502171203210) = box23791_15_gram22_run0 :=
  box23791_15_gram22_run0_eq

private def box23791_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram22_run0 0 0 0 7 (122699774546068) false).map Grid.toRows)
private def box23791_15_gram22_left : Option (Grid 12) := box23791_15_gram22_leftRows.map Grid.ofRows
private theorem box23791_15_gram22_left_eq : splitChild? row23791Orientation.signs box23791_15_gram22_run0 0 0 0 7 (122699774546068) false = box23791_15_gram22_left := by decide +kernel

private def box23791_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram22_run0 0 0 0 7 (122699774546068) true).map Grid.toRows)
private def box23791_15_gram22_right : Option (Grid 12) := box23791_15_gram22_rightRows.map Grid.ofRows
private theorem box23791_15_gram22_right_eq : splitChild? row23791Orientation.signs box23791_15_gram22_run0 0 0 0 7 (122699774546068) true = box23791_15_gram22_right := by decide +kernel

private def box23791_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram22_left.bind (run row23791Orientation.signs 7 0x92a7a297a2969753a67173217120))).map Grid.toRows)
private def box23791_15_gram23_run0 : Option (Grid 12) := box23791_15_gram23_run0Rows.map Grid.ofRows
private theorem box23791_15_gram23_run0_eq : (box23791_15_gram22_left.bind (run row23791Orientation.signs 7 0x92a7a297a2969753a67173217120)) = box23791_15_gram23_run0 := by decide +kernel

private theorem box23791_15_gram23_run : box23791_15_gram22_left.bind (run row23791Orientation.signs 7 0x92a7a297a2969753a67173217120) = box23791_15_gram23_run0 :=
  box23791_15_gram23_run0_eq

def box23791_15_gram23 : Tree 12 := .close 7 0x92a7a297a2969753a67173217120
private theorem box23791_15_gram23_checked : box23791_15_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram23_run (by decide +kernel)

private def box23791_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram22_right.bind (run row23791Orientation.signs 11 0x92a7a297a29697537532a67176217321762073207120))).map Grid.toRows)
private def box23791_15_gram24_run0 : Option (Grid 12) := box23791_15_gram24_run0Rows.map Grid.ofRows
private theorem box23791_15_gram24_run0_eq : (box23791_15_gram22_right.bind (run row23791Orientation.signs 11 0x92a7a297a29697537532a67176217321762073207120)) = box23791_15_gram24_run0 := by decide +kernel

private theorem box23791_15_gram24_run : box23791_15_gram22_right.bind (run row23791Orientation.signs 11 0x92a7a297a29697537532a67176217321762073207120) = box23791_15_gram24_run0 :=
  box23791_15_gram24_run0_eq

def box23791_15_gram24 : Tree 12 := .close 11 0x92a7a297a29697537532a67176217321762073207120
private theorem box23791_15_gram24_checked : box23791_15_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram24_run (by decide +kernel)

def box23791_15_gram22 : Tree 12 := .split 26 0x958692838261923185219186a1769863916281328261923163217620918692839863635261526052813282615321502171203210 0 7 (122699774546068) box23791_15_gram23 box23791_15_gram24
private theorem box23791_15_gram22_checked : box23791_15_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram22_run box23791_15_gram22_left_eq box23791_15_gram22_right_eq box23791_15_gram23_checked box23791_15_gram24_checked

def box23791_15_gram20 : Tree 12 := .split 1 0x7620 1 2 (83096792767235) box23791_15_gram21 box23791_15_gram22
private theorem box23791_15_gram20_checked : box23791_15_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram20_run box23791_15_gram20_left_eq box23791_15_gram20_right_eq box23791_15_gram21_checked box23791_15_gram22_checked

def box23791_15_gram16 : Tree 12 := .split 15 0x642181326481548182614251853281325481826161526052853250213210 0 7 (117582189809763) box23791_15_gram17 box23791_15_gram20
private theorem box23791_15_gram16_checked : box23791_15_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram16_run box23791_15_gram16_left_eq box23791_15_gram16_right_eq box23791_15_gram17_checked box23791_15_gram20_checked

def box23791_15_gram12 : Tree 12 := .split 0 0x0 1 2 (76771249129889) box23791_15_gram13 box23791_15_gram16
private theorem box23791_15_gram12_checked : box23791_15_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram12_run box23791_15_gram12_left_eq box23791_15_gram12_right_eq box23791_15_gram13_checked box23791_15_gram16_checked

def box23791_15_gram4 : Tree 12 := .split 2 0x60525021 0 7 (107347020337153) box23791_15_gram5 box23791_15_gram12
theorem box23791_15_gram4_checked : box23791_15_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram4_run box23791_15_gram4_left_eq box23791_15_gram4_right_eq box23791_15_gram5_checked box23791_15_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
