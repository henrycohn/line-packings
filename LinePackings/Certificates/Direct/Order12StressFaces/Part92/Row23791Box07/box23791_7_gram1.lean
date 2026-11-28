module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box07.Bounds

/-! # Gram checks for row 23791 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram0_left.bind (run row23791Orientation.signs 5 0x32106152213032102160))).map Grid.toRows)
private def box23791_7_gram1_run0 : Option (Grid 12) := box23791_7_gram1_run0Rows.map Grid.ofRows
private theorem box23791_7_gram1_run0_eq : (box23791_7_gram0_left.bind (run row23791Orientation.signs 5 0x32106152213032102160)) = box23791_7_gram1_run0 := by decide +kernel

private theorem box23791_7_gram1_run : box23791_7_gram0_left.bind (run row23791Orientation.signs 5 0x32106152213032102160) = box23791_7_gram1_run0 :=
  box23791_7_gram1_run0_eq

private def box23791_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram1_run0 0 0 0 7 (77418901606673) false).map Grid.toRows)
private def box23791_7_gram1_left : Option (Grid 12) := box23791_7_gram1_leftRows.map Grid.ofRows
private theorem box23791_7_gram1_left_eq : splitChild? row23791Orientation.signs box23791_7_gram1_run0 0 0 0 7 (77418901606673) false = box23791_7_gram1_left := by decide +kernel

private def box23791_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram1_run0 0 0 0 7 (77418901606673) true).map Grid.toRows)
private def box23791_7_gram1_right : Option (Grid 12) := box23791_7_gram1_rightRows.map Grid.ofRows
private theorem box23791_7_gram1_right_eq : splitChild? row23791Orientation.signs box23791_7_gram1_run0 0 0 0 7 (77418901606673) true = box23791_7_gram1_right := by decide +kernel

private def box23791_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram1_left.bind (run row23791Orientation.signs 32 0x731071a991a7a1767395917571a474539153a1624351716073505310a697a297927643827562506261524251847054709760216021307620607250727562706287617690718097608072768187619750713076207320))).map Grid.toRows)
private def box23791_7_gram2_run0 : Option (Grid 12) := box23791_7_gram2_run0Rows.map Grid.ofRows
private theorem box23791_7_gram2_run0_eq : (box23791_7_gram1_left.bind (run row23791Orientation.signs 32 0x731071a991a7a1767395917571a474539153a1624351716073505310a697a297927643827562506261524251847054709760216021307620607250727562706287617690718097608072768187619750713076207320)) = box23791_7_gram2_run0 := by decide +kernel

private def box23791_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram2_run0.bind (run row23791Orientation.signs 11 0x731071a991a7a1767395917571a474539153a1624351))).map Grid.toRows)
private def box23791_7_gram2_run32 : Option (Grid 12) := box23791_7_gram2_run32Rows.map Grid.ofRows
private theorem box23791_7_gram2_run32_eq : (box23791_7_gram2_run0.bind (run row23791Orientation.signs 11 0x731071a991a7a1767395917571a474539153a1624351)) = box23791_7_gram2_run32 := by decide +kernel

private theorem box23791_7_gram2_run : box23791_7_gram1_left.bind (run row23791Orientation.signs 43 0x731071a991a7a1767395917571a474539153a1624351716073505310a697a297927643827562506261524251847054709760216021307620607250727562706287617690718097608072768187619750713076207320) = box23791_7_gram2_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x731071a991a7a1767395917571a474539153a1624351716073505310a697a297927643827562506261524251847054709760216021307620607250727562706287617690718097608072768187619750713076207320 box23791_7_gram2_run0_eq (box23791_7_gram2_run32_eq)

def box23791_7_gram2 : Tree 12 := .close 43 0x731071a991a7a1767395917571a474539153a1624351716073505310a697a297927643827562506261524251847054709760216021307620607250727562706287617690718097608072768187619750713076207320
private theorem box23791_7_gram2_checked : box23791_7_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram2_run (by decide +kernel)

private theorem box23791_7_gram3_run : box23791_7_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_7_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_7_gram1_right

private def box23791_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram1_right 0 0 1 2 (82969764997616) false).map Grid.toRows)
private def box23791_7_gram3_left : Option (Grid 12) := box23791_7_gram3_leftRows.map Grid.ofRows
private theorem box23791_7_gram3_left_eq : splitChild? row23791Orientation.signs box23791_7_gram1_right 0 0 1 2 (82969764997616) false = box23791_7_gram3_left := by decide +kernel

private def box23791_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram1_right 0 0 1 2 (82969764997616) true).map Grid.toRows)
private def box23791_7_gram3_right : Option (Grid 12) := box23791_7_gram3_rightRows.map Grid.ofRows
private theorem box23791_7_gram3_right_eq : splitChild? row23791Orientation.signs box23791_7_gram1_right 0 0 1 2 (82969764997616) true = box23791_7_gram3_right := by decide +kernel

private def box23791_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram3_left.bind (run row23791Orientation.signs 27 0x843281328032648182618061532132109186928398636352813282619160216063103210615260528132502121606052502142103210))).map Grid.toRows)
private def box23791_7_gram4_run0 : Option (Grid 12) := box23791_7_gram4_run0Rows.map Grid.ofRows
private theorem box23791_7_gram4_run0_eq : (box23791_7_gram3_left.bind (run row23791Orientation.signs 27 0x843281328032648182618061532132109186928398636352813282619160216063103210615260528132502121606052502142103210)) = box23791_7_gram4_run0 := by decide +kernel

private theorem box23791_7_gram4_run : box23791_7_gram3_left.bind (run row23791Orientation.signs 27 0x843281328032648182618061532132109186928398636352813282619160216063103210615260528132502121606052502142103210) = box23791_7_gram4_run0 :=
  box23791_7_gram4_run0_eq

private def box23791_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram4_run0 0 0 0 7 (98972971987938) false).map Grid.toRows)
private def box23791_7_gram4_left : Option (Grid 12) := box23791_7_gram4_leftRows.map Grid.ofRows
private theorem box23791_7_gram4_left_eq : splitChild? row23791Orientation.signs box23791_7_gram4_run0 0 0 0 7 (98972971987938) false = box23791_7_gram4_left := by decide +kernel

private def box23791_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram4_run0 0 0 0 7 (98972971987938) true).map Grid.toRows)
private def box23791_7_gram4_right : Option (Grid 12) := box23791_7_gram4_rightRows.map Grid.ofRows
private theorem box23791_7_gram4_right_eq : splitChild? row23791Orientation.signs box23791_7_gram4_run0 0 0 0 7 (98972971987938) true = box23791_7_gram4_right := by decide +kernel

private def box23791_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram4_left.bind (run row23791Orientation.signs 20 0x547075324260739575324381748084706470b2877395768164818761847097608720762073207120))).map Grid.toRows)
private def box23791_7_gram5_run0 : Option (Grid 12) := box23791_7_gram5_run0Rows.map Grid.ofRows
private theorem box23791_7_gram5_run0_eq : (box23791_7_gram4_left.bind (run row23791Orientation.signs 20 0x547075324260739575324381748084706470b2877395768164818761847097608720762073207120)) = box23791_7_gram5_run0 := by decide +kernel

private theorem box23791_7_gram5_run : box23791_7_gram4_left.bind (run row23791Orientation.signs 20 0x547075324260739575324381748084706470b2877395768164818761847097608720762073207120) = box23791_7_gram5_run0 :=
  box23791_7_gram5_run0_eq

private def box23791_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram5_run0 0 0 1 2 (69521482537192) false).map Grid.toRows)
private def box23791_7_gram5_left : Option (Grid 12) := box23791_7_gram5_leftRows.map Grid.ofRows
private theorem box23791_7_gram5_left_eq : splitChild? row23791Orientation.signs box23791_7_gram5_run0 0 0 1 2 (69521482537192) false = box23791_7_gram5_left := by decide +kernel

private def box23791_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram5_run0 0 0 1 2 (69521482537192) true).map Grid.toRows)
private def box23791_7_gram5_right : Option (Grid 12) := box23791_7_gram5_rightRows.map Grid.ofRows
private theorem box23791_7_gram5_right_eq : splitChild? row23791Orientation.signs box23791_7_gram5_run0 0 0 1 2 (69521482537192) true = box23791_7_gram5_right := by decide +kernel

private def box23791_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram5_left.bind (run row23791Orientation.signs 20 0x73212160731071b4b184b18271626052843274328132826173514351325153215021712061204210))).map Grid.toRows)
private def box23791_7_gram6_run0 : Option (Grid 12) := box23791_7_gram6_run0Rows.map Grid.ofRows
private theorem box23791_7_gram6_run0_eq : (box23791_7_gram5_left.bind (run row23791Orientation.signs 20 0x73212160731071b4b184b18271626052843274328132826173514351325153215021712061204210)) = box23791_7_gram6_run0 := by decide +kernel

private theorem box23791_7_gram6_run : box23791_7_gram5_left.bind (run row23791Orientation.signs 20 0x73212160731071b4b184b18271626052843274328132826173514351325153215021712061204210) = box23791_7_gram6_run0 :=
  box23791_7_gram6_run0_eq

def box23791_7_gram6 : Tree 12 := .close 20 0x73212160731071b4b184b18271626052843274328132826173514351325153215021712061204210
private theorem box23791_7_gram6_checked : box23791_7_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram6_run (by decide +kernel)

private def box23791_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram5_right.bind (run row23791Orientation.signs 32 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697a297a8969186a076739571a4a18297629562753274328132803276818261806143514251923190315470a8b7a697a297a896918673959283a07297629562916275327432813276814381428187618261425192318470746076206410a29791867395928398639753916263526152605281328032923153215021732071203210))).map Grid.toRows)
private def box23791_7_gram7_run0 : Option (Grid 12) := box23791_7_gram7_run0Rows.map Grid.ofRows
private theorem box23791_7_gram7_run0_eq : (box23791_7_gram5_right.bind (run row23791Orientation.signs 32 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697a297a8969186a076739571a4a18297629562753274328132803276818261806143514251923190315470a8b7a697a297a896918673959283a07297629562916275327432813276814381428187618261425192318470746076206410a29791867395928398639753916263526152605281328032923153215021732071203210)) = box23791_7_gram7_run0 := by decide +kernel

private def box23791_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram7_run0.bind (run row23791Orientation.signs 32 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697a297a8969186a076739571a4a18297629562753274328132803276818261806143514251923190315470a8b7a697a297a896918673959283a072976295629162))).map Grid.toRows)
private def box23791_7_gram7_run32 : Option (Grid 12) := box23791_7_gram7_run32Rows.map Grid.ofRows
private theorem box23791_7_gram7_run32_eq : (box23791_7_gram7_run0.bind (run row23791Orientation.signs 32 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697a297a8969186a076739571a4a18297629562753274328132803276818261806143514251923190315470a8b7a697a297a896918673959283a072976295629162)) = box23791_7_gram7_run32 := by decide +kernel

private def box23791_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram7_run32.bind (run row23791Orientation.signs 25 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697))).map Grid.toRows)
private def box23791_7_gram7_run64 : Option (Grid 12) := box23791_7_gram7_run64Rows.map Grid.ofRows
private theorem box23791_7_gram7_run64_eq : (box23791_7_gram7_run32.bind (run row23791Orientation.signs 25 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697)) = box23791_7_gram7_run64 := by decide +kernel

private theorem box23791_7_gram7_run : box23791_7_gram5_right.bind (run row23791Orientation.signs 89 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697a297a8969186a076739571a4a18297629562753274328132803276818261806143514251923190315470a8b7a697a297a896918673959283a07297629562916275327432813276814381428187618261425192318470746076206410a29791867395928398639753916263526152605281328032923153215021732071203210) = box23791_7_gram7_run64 :=
  run_from_eq row23791Orientation.signs 32 57 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697a297a8969186a076739571a4a18297629562753274328132803276818261806143514251923190315470a8b7a697a297a896918673959283a07297629562916275327432813276814381428187618261425192318470746076206410a29791867395928398639753916263526152605281328032923153215021732071203210 box23791_7_gram7_run0_eq (run_from_eq row23791Orientation.signs 32 25 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697a297a8969186a076739571a4a18297629562753274328132803276818261806143514251923190315470a8b7a697a297a896918673959283a072976295629162 box23791_7_gram7_run32_eq (box23791_7_gram7_run64_eq))

def box23791_7_gram7 : Tree 12 := .close 89 0xa693a372a391a671a24176217321731091a7a17671a44273a182743281327681437182614261425164905470a86094a7a697a297a8969186a076739571a4a18297629562753274328132803276818261806143514251923190315470a8b7a697a297a896918673959283a07297629562916275327432813276814381428187618261425192318470746076206410a29791867395928398639753916263526152605281328032923153215021732071203210
private theorem box23791_7_gram7_checked : box23791_7_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram7_run (by decide +kernel)

def box23791_7_gram5 : Tree 12 := .split 20 0x547075324260739575324381748084706470b2877395768164818761847097608720762073207120 1 2 (69521482537192) box23791_7_gram6 box23791_7_gram7
private theorem box23791_7_gram5_checked : box23791_7_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram5_run box23791_7_gram5_left_eq box23791_7_gram5_right_eq box23791_7_gram6_checked box23791_7_gram7_checked

private def box23791_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram4_right.bind (run row23791Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23791_7_gram8_run0 : Option (Grid 12) := box23791_7_gram8_run0Rows.map Grid.ofRows
private theorem box23791_7_gram8_run0_eq : (box23791_7_gram4_right.bind (run row23791Orientation.signs 1 0x7620)) = box23791_7_gram8_run0 := by decide +kernel

private theorem box23791_7_gram8_run : box23791_7_gram4_right.bind (run row23791Orientation.signs 1 0x7620) = box23791_7_gram8_run0 :=
  box23791_7_gram8_run0_eq

private def box23791_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram8_run0 0 0 1 2 (69521482537192) false).map Grid.toRows)
private def box23791_7_gram8_left : Option (Grid 12) := box23791_7_gram8_leftRows.map Grid.ofRows
private theorem box23791_7_gram8_left_eq : splitChild? row23791Orientation.signs box23791_7_gram8_run0 0 0 1 2 (69521482537192) false = box23791_7_gram8_left := by decide +kernel

private def box23791_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram8_run0 0 0 1 2 (69521482537192) true).map Grid.toRows)
private def box23791_7_gram8_right : Option (Grid 12) := box23791_7_gram8_rightRows.map Grid.ofRows
private theorem box23791_7_gram8_right_eq : splitChild? row23791Orientation.signs box23791_7_gram8_run0 0 0 1 2 (69521482537192) true = box23791_7_gram8_right := by decide +kernel

private def box23791_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram8_left.bind (run row23791Orientation.signs 32 0xb04343b2b382b082b372b072b2814371b2717321432171b4b184b182813243814281847187618261802174607160216076206410b2876052843281328761826132515021712061204210))).map Grid.toRows)
private def box23791_7_gram9_run0 : Option (Grid 12) := box23791_7_gram9_run0Rows.map Grid.ofRows
private theorem box23791_7_gram9_run0_eq : (box23791_7_gram8_left.bind (run row23791Orientation.signs 32 0xb04343b2b382b082b372b072b2814371b2717321432171b4b184b182813243814281847187618261802174607160216076206410b2876052843281328761826132515021712061204210)) = box23791_7_gram9_run0 := by decide +kernel

private def box23791_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram9_run0.bind (run row23791Orientation.signs 5 0xb04343b2b382b082b372))).map Grid.toRows)
private def box23791_7_gram9_run32 : Option (Grid 12) := box23791_7_gram9_run32Rows.map Grid.ofRows
private theorem box23791_7_gram9_run32_eq : (box23791_7_gram9_run0.bind (run row23791Orientation.signs 5 0xb04343b2b382b082b372)) = box23791_7_gram9_run32 := by decide +kernel

private theorem box23791_7_gram9_run : box23791_7_gram8_left.bind (run row23791Orientation.signs 37 0xb04343b2b382b082b372b072b2814371b2717321432171b4b184b182813243814281847187618261802174607160216076206410b2876052843281328761826132515021712061204210) = box23791_7_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 5 0xb04343b2b382b082b372b072b2814371b2717321432171b4b184b182813243814281847187618261802174607160216076206410b2876052843281328761826132515021712061204210 box23791_7_gram9_run0_eq (box23791_7_gram9_run32_eq)

def box23791_7_gram9 : Tree 12 := .close 37 0xb04343b2b382b082b372b072b2814371b2717321432171b4b184b182813243814281847187618261802174607160216076206410b2876052843281328761826132515021712061204210
private theorem box23791_7_gram9_checked : box23791_7_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram9_run (by decide +kernel)

private def box23791_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram8_right.bind (run row23791Orientation.signs 30 0xb382548182619031918691628532813282619231813282616410b2879186928398639162635261526052753281329231872153215021732071203210))).map Grid.toRows)
private def box23791_7_gram10_run0 : Option (Grid 12) := box23791_7_gram10_run0Rows.map Grid.ofRows
private theorem box23791_7_gram10_run0_eq : (box23791_7_gram8_right.bind (run row23791Orientation.signs 30 0xb382548182619031918691628532813282619231813282616410b2879186928398639162635261526052753281329231872153215021732071203210)) = box23791_7_gram10_run0 := by decide +kernel

private theorem box23791_7_gram10_run : box23791_7_gram8_right.bind (run row23791Orientation.signs 30 0xb382548182619031918691628532813282619231813282616410b2879186928398639162635261526052753281329231872153215021732071203210) = box23791_7_gram10_run0 :=
  box23791_7_gram10_run0_eq

private def box23791_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram10_run0 0 0 0 7 (109750007178571) false).map Grid.toRows)
private def box23791_7_gram10_left : Option (Grid 12) := box23791_7_gram10_leftRows.map Grid.ofRows
private theorem box23791_7_gram10_left_eq : splitChild? row23791Orientation.signs box23791_7_gram10_run0 0 0 0 7 (109750007178571) false = box23791_7_gram10_left := by decide +kernel

private def box23791_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram10_run0 0 0 0 7 (109750007178571) true).map Grid.toRows)
private def box23791_7_gram10_right : Option (Grid 12) := box23791_7_gram10_rightRows.map Grid.ofRows
private theorem box23791_7_gram10_right_eq : splitChild? row23791Orientation.signs box23791_7_gram10_run0 0 0 0 7 (109750007178571) true = box23791_7_gram10_right := by decide +kernel

private def box23791_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram10_left.bind (run row23791Orientation.signs 32 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1b6814321649094a7b16442737432b68164214321649094a7b16442737432b681425164214321649094a7b164427374325432b681425154314321b1644273b681437164214321b164b6814261425164215470b164b182b681647174514251642164705470b287b184753284328471876174514251547097607460762073207120))).map Grid.toRows)
private def box23791_7_gram11_run0 : Option (Grid 12) := box23791_7_gram11_run0Rows.map Grid.ofRows
private theorem box23791_7_gram11_run0_eq : (box23791_7_gram10_left.bind (run row23791Orientation.signs 32 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1b6814321649094a7b16442737432b68164214321649094a7b16442737432b681425164214321649094a7b164427374325432b681425154314321b1644273b681437164214321b164b6814261425164215470b164b182b681647174514251642164705470b287b184753284328471876174514251547097607460762073207120)) = box23791_7_gram11_run0 := by decide +kernel

private def box23791_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram11_run0.bind (run row23791Orientation.signs 32 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1b6814321649094a7b16442737432b68164214321649094a7b16442737432b681425164214321649094a7b164427374325432b681425154314321b1644273b681))).map Grid.toRows)
private def box23791_7_gram11_run32 : Option (Grid 12) := box23791_7_gram11_run32Rows.map Grid.ofRows
private theorem box23791_7_gram11_run32_eq : (box23791_7_gram11_run0.bind (run row23791Orientation.signs 32 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1b6814321649094a7b16442737432b68164214321649094a7b16442737432b681425164214321649094a7b164427374325432b681425154314321b1644273b681)) = box23791_7_gram11_run32 := by decide +kernel

private def box23791_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram11_run32.bind (run row23791Orientation.signs 25 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1))).map Grid.toRows)
private def box23791_7_gram11_run64 : Option (Grid 12) := box23791_7_gram11_run64Rows.map Grid.ofRows
private theorem box23791_7_gram11_run64_eq : (box23791_7_gram11_run32.bind (run row23791Orientation.signs 25 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1)) = box23791_7_gram11_run64 := by decide +kernel

private theorem box23791_7_gram11_run : box23791_7_gram10_left.bind (run row23791Orientation.signs 89 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1b6814321649094a7b16442737432b68164214321649094a7b16442737432b681425164214321649094a7b164427374325432b681425154314321b1644273b681437164214321b164b6814261425164215470b164b182b681647174514251642164705470b287b184753284328471876174514251547097607460762073207120) = box23791_7_gram11_run64 :=
  run_from_eq row23791Orientation.signs 32 57 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1b6814321649094a7b16442737432b68164214321649094a7b16442737432b681425164214321649094a7b164427374325432b681425154314321b1644273b681437164214321b164b6814261425164215470b164b182b681647174514251642164705470b287b184753284328471876174514251547097607460762073207120 box23791_7_gram11_run0_eq (run_from_eq row23791Orientation.signs 32 25 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1b6814321649094a7b16442737432b68164214321649094a7b16442737432b681425164214321649094a7b164427374325432b681425154314321b1644273b681 box23791_7_gram11_run32_eq (box23791_7_gram11_run64_eq))

private def box23791_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram11_run64 0 0 1 2 (76245623767404) false).map Grid.toRows)
private def box23791_7_gram11_left : Option (Grid 12) := box23791_7_gram11_leftRows.map Grid.ofRows
private theorem box23791_7_gram11_left_eq : splitChild? row23791Orientation.signs box23791_7_gram11_run64 0 0 1 2 (76245623767404) false = box23791_7_gram11_left := by decide +kernel

private def box23791_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram11_run64 0 0 1 2 (76245623767404) true).map Grid.toRows)
private def box23791_7_gram11_right : Option (Grid 12) := box23791_7_gram11_rightRows.map Grid.ofRows
private theorem box23791_7_gram11_right_eq : splitChild? row23791Orientation.signs box23791_7_gram11_run64 0 0 1 2 (76245623767404) true = box23791_7_gram11_right := by decide +kernel

private def box23791_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram11_left.bind (run row23791Orientation.signs 9 0x71b4b184b182843281328261432171203210))).map Grid.toRows)
private def box23791_7_gram12_run0 : Option (Grid 12) := box23791_7_gram12_run0Rows.map Grid.ofRows
private theorem box23791_7_gram12_run0_eq : (box23791_7_gram11_left.bind (run row23791Orientation.signs 9 0x71b4b184b182843281328261432171203210)) = box23791_7_gram12_run0 := by decide +kernel

private theorem box23791_7_gram12_run : box23791_7_gram11_left.bind (run row23791Orientation.signs 9 0x71b4b184b182843281328261432171203210) = box23791_7_gram12_run0 :=
  box23791_7_gram12_run0_eq

def box23791_7_gram12 : Tree 12 := .close 9 0x71b4b184b182843281328261432171203210
private theorem box23791_7_gram12_checked : box23791_7_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram12_run (by decide +kernel)

private def box23791_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram11_right.bind (run row23791Orientation.signs 7 0x81b4b18284328132826143213210))).map Grid.toRows)
private def box23791_7_gram13_run0 : Option (Grid 12) := box23791_7_gram13_run0Rows.map Grid.ofRows
private theorem box23791_7_gram13_run0_eq : (box23791_7_gram11_right.bind (run row23791Orientation.signs 7 0x81b4b18284328132826143213210)) = box23791_7_gram13_run0 := by decide +kernel

private theorem box23791_7_gram13_run : box23791_7_gram11_right.bind (run row23791Orientation.signs 7 0x81b4b18284328132826143213210) = box23791_7_gram13_run0 :=
  box23791_7_gram13_run0_eq

def box23791_7_gram13 : Tree 12 := .close 7 0x81b4b18284328132826143213210
private theorem box23791_7_gram13_checked : box23791_7_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram13_run (by decide +kernel)

def box23791_7_gram11 : Tree 12 := .split 89 0x42b7b28787b1b281b164b182b6816481642142b7b287b16487b184b1b681b281b164b182b681649094a7b287b164743287b1b6814321649094a7b16442737432b68164214321649094a7b16442737432b681425164214321649094a7b164427374325432b681425154314321b1644273b681437164214321b164b6814261425164215470b164b182b681647174514251642164705470b287b184753284328471876174514251547097607460762073207120 1 2 (76245623767404) box23791_7_gram12 box23791_7_gram13
private theorem box23791_7_gram11_checked : box23791_7_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram11_run box23791_7_gram11_left_eq box23791_7_gram11_right_eq box23791_7_gram12_checked box23791_7_gram13_checked

private def box23791_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram10_right.bind (run row23791Orientation.signs 23 0x2071703173212170731071b4b184b18284328471745142515470b273873275325481847187217460762073207120))).map Grid.toRows)
private def box23791_7_gram14_run0 : Option (Grid 12) := box23791_7_gram14_run0Rows.map Grid.ofRows
private theorem box23791_7_gram14_run0_eq : (box23791_7_gram10_right.bind (run row23791Orientation.signs 23 0x2071703173212170731071b4b184b18284328471745142515470b273873275325481847187217460762073207120)) = box23791_7_gram14_run0 := by decide +kernel

private theorem box23791_7_gram14_run : box23791_7_gram10_right.bind (run row23791Orientation.signs 23 0x2071703173212170731071b4b184b18284328471745142515470b273873275325481847187217460762073207120) = box23791_7_gram14_run0 :=
  box23791_7_gram14_run0_eq

def box23791_7_gram14 : Tree 12 := .close 23 0x2071703173212170731071b4b184b18284328471745142515470b273873275325481847187217460762073207120
private theorem box23791_7_gram14_checked : box23791_7_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram14_run (by decide +kernel)

def box23791_7_gram10 : Tree 12 := .split 30 0xb382548182619031918691628532813282619231813282616410b2879186928398639162635261526052753281329231872153215021732071203210 0 7 (109750007178571) box23791_7_gram11 box23791_7_gram14
private theorem box23791_7_gram10_checked : box23791_7_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram10_run box23791_7_gram10_left_eq box23791_7_gram10_right_eq box23791_7_gram11_checked box23791_7_gram14_checked

def box23791_7_gram8 : Tree 12 := .split 1 0x7620 1 2 (69521482537192) box23791_7_gram9 box23791_7_gram10
private theorem box23791_7_gram8_checked : box23791_7_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram8_run box23791_7_gram8_left_eq box23791_7_gram8_right_eq box23791_7_gram9_checked box23791_7_gram10_checked

def box23791_7_gram4 : Tree 12 := .split 27 0x843281328032648182618061532132109186928398636352813282619160216063103210615260528132502121606052502142103210 0 7 (98972971987938) box23791_7_gram5 box23791_7_gram8
private theorem box23791_7_gram4_checked : box23791_7_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram4_run box23791_7_gram4_left_eq box23791_7_gram4_right_eq box23791_7_gram5_checked box23791_7_gram8_checked

private def box23791_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram3_right.bind (run row23791Orientation.signs 32 0xb38281325481826121303210b287b18492839863718263526152853284328132826142512130872032106152813280327681548182618061213071203210615260528532813282615321502121303210615281328261213032106152813282612130321061528132826121303210615221303210))).map Grid.toRows)
private def box23791_7_gram15_run0 : Option (Grid 12) := box23791_7_gram15_run0Rows.map Grid.ofRows
private theorem box23791_7_gram15_run0_eq : (box23791_7_gram3_right.bind (run row23791Orientation.signs 32 0xb38281325481826121303210b287b18492839863718263526152853284328132826142512130872032106152813280327681548182618061213071203210615260528532813282615321502121303210615281328261213032106152813282612130321061528132826121303210615221303210)) = box23791_7_gram15_run0 := by decide +kernel

private def box23791_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram15_run0.bind (run row23791Orientation.signs 26 0xb38281325481826121303210b287b184928398637182635261528532843281328261425121308720321061528132803276815481))).map Grid.toRows)
private def box23791_7_gram15_run32 : Option (Grid 12) := box23791_7_gram15_run32Rows.map Grid.ofRows
private theorem box23791_7_gram15_run32_eq : (box23791_7_gram15_run0.bind (run row23791Orientation.signs 26 0xb38281325481826121303210b287b184928398637182635261528532843281328261425121308720321061528132803276815481)) = box23791_7_gram15_run32 := by decide +kernel

private theorem box23791_7_gram15_run : box23791_7_gram3_right.bind (run row23791Orientation.signs 58 0xb38281325481826121303210b287b18492839863718263526152853284328132826142512130872032106152813280327681548182618061213071203210615260528532813282615321502121303210615281328261213032106152813282612130321061528132826121303210615221303210) = box23791_7_gram15_run32 :=
  run_from_eq row23791Orientation.signs 32 26 0xb38281325481826121303210b287b18492839863718263526152853284328132826142512130872032106152813280327681548182618061213071203210615260528532813282615321502121303210615281328261213032106152813282612130321061528132826121303210615221303210 box23791_7_gram15_run0_eq (box23791_7_gram15_run32_eq)

private def box23791_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram15_run32 0 0 0 7 (98972971987938) false).map Grid.toRows)
private def box23791_7_gram15_left : Option (Grid 12) := box23791_7_gram15_leftRows.map Grid.ofRows
private theorem box23791_7_gram15_left_eq : splitChild? row23791Orientation.signs box23791_7_gram15_run32 0 0 0 7 (98972971987938) false = box23791_7_gram15_left := by decide +kernel

private def box23791_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram15_run32 0 0 0 7 (98972971987938) true).map Grid.toRows)
private def box23791_7_gram15_right : Option (Grid 12) := box23791_7_gram15_rightRows.map Grid.ofRows
private theorem box23791_7_gram15_right_eq : splitChild? row23791Orientation.signs box23791_7_gram15_run32 0 0 0 7 (98972971987938) true = box23791_7_gram15_right := by decide +kernel

private def box23791_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram15_left.bind (run row23791Orientation.signs 32 0x81a7a875a593a562a83287327532a861a6907310a076a37571a47451a541a0315470a17671a4a893a693745140515470a176a37571a4a572753274514051a5415470a1767395a182753240515470a697a297a896739575329760a8b773957690748097608720762073207120))).map Grid.toRows)
private def box23791_7_gram16_run0 : Option (Grid 12) := box23791_7_gram16_run0Rows.map Grid.ofRows
private theorem box23791_7_gram16_run0_eq : (box23791_7_gram15_left.bind (run row23791Orientation.signs 32 0x81a7a875a593a562a83287327532a861a6907310a076a37571a47451a541a0315470a17671a4a893a693745140515470a176a37571a4a572753274514051a5415470a1767395a182753240515470a697a297a896739575329760a8b773957690748097608720762073207120)) = box23791_7_gram16_run0 := by decide +kernel

private def box23791_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram16_run0.bind (run row23791Orientation.signs 22 0x81a7a875a593a562a83287327532a861a6907310a076a37571a47451a541a0315470a17671a4a893a6937451))).map Grid.toRows)
private def box23791_7_gram16_run32 : Option (Grid 12) := box23791_7_gram16_run32Rows.map Grid.ofRows
private theorem box23791_7_gram16_run32_eq : (box23791_7_gram16_run0.bind (run row23791Orientation.signs 22 0x81a7a875a593a562a83287327532a861a6907310a076a37571a47451a541a0315470a17671a4a893a6937451)) = box23791_7_gram16_run32 := by decide +kernel

private theorem box23791_7_gram16_run : box23791_7_gram15_left.bind (run row23791Orientation.signs 54 0x81a7a875a593a562a83287327532a861a6907310a076a37571a47451a541a0315470a17671a4a893a693745140515470a176a37571a4a572753274514051a5415470a1767395a182753240515470a697a297a896739575329760a8b773957690748097608720762073207120) = box23791_7_gram16_run32 :=
  run_from_eq row23791Orientation.signs 32 22 0x81a7a875a593a562a83287327532a861a6907310a076a37571a47451a541a0315470a17671a4a893a693745140515470a176a37571a4a572753274514051a5415470a1767395a182753240515470a697a297a896739575329760a8b773957690748097608720762073207120 box23791_7_gram16_run0_eq (box23791_7_gram16_run32_eq)

def box23791_7_gram16 : Tree 12 := .close 54 0x81a7a875a593a562a83287327532a861a6907310a076a37571a47451a541a0315470a17671a4a893a693745140515470a176a37571a4a572753274514051a5415470a1767395a182753240515470a697a297a896739575329760a8b773957690748097608720762073207120
private theorem box23791_7_gram16_checked : box23791_7_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram16_run (by decide +kernel)

private theorem box23791_7_gram17_run : box23791_7_gram15_right.bind (run row23791Orientation.signs 0 0x0) = box23791_7_gram15_right :=
  run_from_zero row23791Orientation.signs 0 box23791_7_gram15_right

private def box23791_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram15_right 0 0 0 7 (109750007178571) false).map Grid.toRows)
private def box23791_7_gram17_left : Option (Grid 12) := box23791_7_gram17_leftRows.map Grid.ofRows
private theorem box23791_7_gram17_left_eq : splitChild? row23791Orientation.signs box23791_7_gram15_right 0 0 0 7 (109750007178571) false = box23791_7_gram17_left := by decide +kernel

private def box23791_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram15_right 0 0 0 7 (109750007178571) true).map Grid.toRows)
private def box23791_7_gram17_right : Option (Grid 12) := box23791_7_gram17_rightRows.map Grid.ofRows
private theorem box23791_7_gram17_right_eq : splitChild? row23791Orientation.signs box23791_7_gram15_right 0 0 0 7 (109750007178571) true = box23791_7_gram17_right := by decide +kernel

private def box23791_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram17_left.bind (run row23791Orientation.signs 15 0x4261649094a7745154707532743264814381428174809760762073207120))).map Grid.toRows)
private def box23791_7_gram18_run0 : Option (Grid 12) := box23791_7_gram18_run0Rows.map Grid.ofRows
private theorem box23791_7_gram18_run0_eq : (box23791_7_gram17_left.bind (run row23791Orientation.signs 15 0x4261649094a7745154707532743264814381428174809760762073207120)) = box23791_7_gram18_run0 := by decide +kernel

private theorem box23791_7_gram18_run : box23791_7_gram17_left.bind (run row23791Orientation.signs 15 0x4261649094a7745154707532743264814381428174809760762073207120) = box23791_7_gram18_run0 :=
  box23791_7_gram18_run0_eq

private def box23791_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram18_run0 0 0 1 2 (92501184551429) false).map Grid.toRows)
private def box23791_7_gram18_left : Option (Grid 12) := box23791_7_gram18_leftRows.map Grid.ofRows
private theorem box23791_7_gram18_left_eq : splitChild? row23791Orientation.signs box23791_7_gram18_run0 0 0 1 2 (92501184551429) false = box23791_7_gram18_left := by decide +kernel

private def box23791_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram18_run0 0 0 1 2 (92501184551429) true).map Grid.toRows)
private def box23791_7_gram18_right : Option (Grid 12) := box23791_7_gram18_rightRows.map Grid.ofRows
private theorem box23791_7_gram18_right_eq : splitChild? row23791Orientation.signs box23791_7_gram18_run0 0 0 1 2 (92501184551429) true = box23791_7_gram18_right := by decide +kernel

private def box23791_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram18_left.bind (run row23791Orientation.signs 32 0x71a991a797a471a4a174a1939453976295629162a34274324251923154214321762094a7a2979186928354734273986397536352615260527432813243714251732153214321502171203210))).map Grid.toRows)
private def box23791_7_gram19_run0 : Option (Grid 12) := box23791_7_gram19_run0Rows.map Grid.ofRows
private theorem box23791_7_gram19_run0_eq : (box23791_7_gram18_left.bind (run row23791Orientation.signs 32 0x71a991a797a471a4a174a1939453976295629162a34274324251923154214321762094a7a2979186928354734273986397536352615260527432813243714251732153214321502171203210)) = box23791_7_gram19_run0 := by decide +kernel

private def box23791_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram19_run0.bind (run row23791Orientation.signs 6 0x71a991a797a471a4a174a193))).map Grid.toRows)
private def box23791_7_gram19_run32 : Option (Grid 12) := box23791_7_gram19_run32Rows.map Grid.ofRows
private theorem box23791_7_gram19_run32_eq : (box23791_7_gram19_run0.bind (run row23791Orientation.signs 6 0x71a991a797a471a4a174a193)) = box23791_7_gram19_run32 := by decide +kernel

private theorem box23791_7_gram19_run : box23791_7_gram18_left.bind (run row23791Orientation.signs 38 0x71a991a797a471a4a174a1939453976295629162a34274324251923154214321762094a7a2979186928354734273986397536352615260527432813243714251732153214321502171203210) = box23791_7_gram19_run32 :=
  run_from_eq row23791Orientation.signs 32 6 0x71a991a797a471a4a174a1939453976295629162a34274324251923154214321762094a7a2979186928354734273986397536352615260527432813243714251732153214321502171203210 box23791_7_gram19_run0_eq (box23791_7_gram19_run32_eq)

def box23791_7_gram19 : Tree 12 := .close 38 0x71a991a797a471a4a174a1939453976295629162a34274324251923154214321762094a7a2979186928354734273986397536352615260527432813243714251732153214321502171203210
private theorem box23791_7_gram19_checked : box23791_7_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram19_run (by decide +kernel)

private def box23791_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram18_right.bind (run row23791Orientation.signs 29 0x71a4a193a34274324321427091607120321074a994a7a29742739753945374325432437142614251405173215321432150215470213071203210))).map Grid.toRows)
private def box23791_7_gram20_run0 : Option (Grid 12) := box23791_7_gram20_run0Rows.map Grid.ofRows
private theorem box23791_7_gram20_run0_eq : (box23791_7_gram18_right.bind (run row23791Orientation.signs 29 0x71a4a193a34274324321427091607120321074a994a7a29742739753945374325432437142614251405173215321432150215470213071203210)) = box23791_7_gram20_run0 := by decide +kernel

private theorem box23791_7_gram20_run : box23791_7_gram18_right.bind (run row23791Orientation.signs 29 0x71a4a193a34274324321427091607120321074a994a7a29742739753945374325432437142614251405173215321432150215470213071203210) = box23791_7_gram20_run0 :=
  box23791_7_gram20_run0_eq

def box23791_7_gram20 : Tree 12 := .close 29 0x71a4a193a34274324321427091607120321074a994a7a29742739753945374325432437142614251405173215321432150215470213071203210
private theorem box23791_7_gram20_checked : box23791_7_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram20_run (by decide +kernel)

def box23791_7_gram18 : Tree 12 := .split 15 0x4261649094a7745154707532743264814381428174809760762073207120 1 2 (92501184551429) box23791_7_gram19 box23791_7_gram20
private theorem box23791_7_gram18_checked : box23791_7_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram18_run box23791_7_gram18_left_eq box23791_7_gram18_right_eq box23791_7_gram19_checked box23791_7_gram20_checked

private def box23791_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram17_right.bind (run row23791Orientation.signs 27 0x217071b4b18484b2b18284b14281745171b4b184b273b382b18284b1b273b382b182b273b382b273b3827410b2737532732173207120))).map Grid.toRows)
private def box23791_7_gram21_run0 : Option (Grid 12) := box23791_7_gram21_run0Rows.map Grid.ofRows
private theorem box23791_7_gram21_run0_eq : (box23791_7_gram17_right.bind (run row23791Orientation.signs 27 0x217071b4b18484b2b18284b14281745171b4b184b273b382b18284b1b273b382b182b273b382b273b3827410b2737532732173207120)) = box23791_7_gram21_run0 := by decide +kernel

private theorem box23791_7_gram21_run : box23791_7_gram17_right.bind (run row23791Orientation.signs 27 0x217071b4b18484b2b18284b14281745171b4b184b273b382b18284b1b273b382b182b273b382b273b3827410b2737532732173207120) = box23791_7_gram21_run0 :=
  box23791_7_gram21_run0_eq

def box23791_7_gram21 : Tree 12 := .close 27 0x217071b4b18484b2b18284b14281745171b4b184b273b382b18284b1b273b382b182b273b382b273b3827410b2737532732173207120
private theorem box23791_7_gram21_checked : box23791_7_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram21_run (by decide +kernel)

def box23791_7_gram17 : Tree 12 := .split 0 0x0 0 7 (109750007178571) box23791_7_gram18 box23791_7_gram21
private theorem box23791_7_gram17_checked : box23791_7_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram17_run box23791_7_gram17_left_eq box23791_7_gram17_right_eq box23791_7_gram18_checked box23791_7_gram21_checked

def box23791_7_gram15 : Tree 12 := .split 58 0xb38281325481826121303210b287b18492839863718263526152853284328132826142512130872032106152813280327681548182618061213071203210615260528532813282615321502121303210615281328261213032106152813282612130321061528132826121303210615221303210 0 7 (98972971987938) box23791_7_gram16 box23791_7_gram17
private theorem box23791_7_gram15_checked : box23791_7_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram15_run box23791_7_gram15_left_eq box23791_7_gram15_right_eq box23791_7_gram16_checked box23791_7_gram17_checked

def box23791_7_gram3 : Tree 12 := .split 0 0x0 1 2 (82969764997616) box23791_7_gram4 box23791_7_gram15
private theorem box23791_7_gram3_checked : box23791_7_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram3_run box23791_7_gram3_left_eq box23791_7_gram3_right_eq box23791_7_gram4_checked box23791_7_gram15_checked

def box23791_7_gram1 : Tree 12 := .split 5 0x32106152213032102160 0 7 (77418901606673) box23791_7_gram2 box23791_7_gram3
theorem box23791_7_gram1_checked : box23791_7_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram1_run box23791_7_gram1_left_eq box23791_7_gram1_right_eq box23791_7_gram2_checked box23791_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
