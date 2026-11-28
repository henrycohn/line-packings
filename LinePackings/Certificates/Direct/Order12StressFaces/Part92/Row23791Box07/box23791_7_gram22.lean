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
private def box23791_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram0_right.bind (run row23791Orientation.signs 7 0x2130321021303210216021303210))).map Grid.toRows)
private def box23791_7_gram22_run0 : Option (Grid 12) := box23791_7_gram22_run0Rows.map Grid.ofRows
private theorem box23791_7_gram22_run0_eq : (box23791_7_gram0_right.bind (run row23791Orientation.signs 7 0x2130321021303210216021303210)) = box23791_7_gram22_run0 := by decide +kernel

private theorem box23791_7_gram22_run : box23791_7_gram0_right.bind (run row23791Orientation.signs 7 0x2130321021303210216021303210) = box23791_7_gram22_run0 :=
  box23791_7_gram22_run0_eq

private def box23791_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram22_run0 0 0 0 7 (163635206381590) false).map Grid.toRows)
private def box23791_7_gram22_left : Option (Grid 12) := box23791_7_gram22_leftRows.map Grid.ofRows
private theorem box23791_7_gram22_left_eq : splitChild? row23791Orientation.signs box23791_7_gram22_run0 0 0 0 7 (163635206381590) false = box23791_7_gram22_left := by decide +kernel

private def box23791_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram22_run0 0 0 0 7 (163635206381590) true).map Grid.toRows)
private def box23791_7_gram22_right : Option (Grid 12) := box23791_7_gram22_rightRows.map Grid.ofRows
private theorem box23791_7_gram22_right_eq : splitChild? row23791Orientation.signs box23791_7_gram22_run0 0 0 0 7 (163635206381590) true = box23791_7_gram22_right := by decide +kernel

private theorem box23791_7_gram23_run : box23791_7_gram22_left.bind (run row23791Orientation.signs 0 0x0) = box23791_7_gram22_left :=
  run_from_zero row23791Orientation.signs 0 box23791_7_gram22_left

private def box23791_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram22_left 0 0 1 2 (82969764997616) false).map Grid.toRows)
private def box23791_7_gram23_left : Option (Grid 12) := box23791_7_gram23_leftRows.map Grid.ofRows
private theorem box23791_7_gram23_left_eq : splitChild? row23791Orientation.signs box23791_7_gram22_left 0 0 1 2 (82969764997616) false = box23791_7_gram23_left := by decide +kernel

private def box23791_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram22_left 0 0 1 2 (82969764997616) true).map Grid.toRows)
private def box23791_7_gram23_right : Option (Grid 12) := box23791_7_gram23_rightRows.map Grid.ofRows
private theorem box23791_7_gram23_right_eq : splitChild? row23791Orientation.signs box23791_7_gram22_left 0 0 1 2 (82969764997616) true = box23791_7_gram23_right := by decide +kernel

private def box23791_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram23_left.bind (run row23791Orientation.signs 13 0x8132648182613210b18461522160605281328421502142103210))).map Grid.toRows)
private def box23791_7_gram24_run0 : Option (Grid 12) := box23791_7_gram24_run0Rows.map Grid.ofRows
private theorem box23791_7_gram24_run0_eq : (box23791_7_gram23_left.bind (run row23791Orientation.signs 13 0x8132648182613210b18461522160605281328421502142103210)) = box23791_7_gram24_run0 := by decide +kernel

private theorem box23791_7_gram24_run : box23791_7_gram23_left.bind (run row23791Orientation.signs 13 0x8132648182613210b18461522160605281328421502142103210) = box23791_7_gram24_run0 :=
  box23791_7_gram24_run0_eq

private def box23791_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram24_run0 0 0 0 7 (142081124375397) false).map Grid.toRows)
private def box23791_7_gram24_left : Option (Grid 12) := box23791_7_gram24_leftRows.map Grid.ofRows
private theorem box23791_7_gram24_left_eq : splitChild? row23791Orientation.signs box23791_7_gram24_run0 0 0 0 7 (142081124375397) false = box23791_7_gram24_left := by decide +kernel

private def box23791_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram24_run0 0 0 0 7 (142081124375397) true).map Grid.toRows)
private def box23791_7_gram24_right : Option (Grid 12) := box23791_7_gram24_rightRows.map Grid.ofRows
private theorem box23791_7_gram24_right_eq : splitChild? row23791Orientation.signs box23791_7_gram24_run0 0 0 0 7 (142081124375397) true = box23791_7_gram24_right := by decide +kernel

private def box23791_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram24_left.bind (run row23791Orientation.signs 4 0xb287876171607620))).map Grid.toRows)
private def box23791_7_gram25_run0 : Option (Grid 12) := box23791_7_gram25_run0Rows.map Grid.ofRows
private theorem box23791_7_gram25_run0_eq : (box23791_7_gram24_left.bind (run row23791Orientation.signs 4 0xb287876171607620)) = box23791_7_gram25_run0 := by decide +kernel

private theorem box23791_7_gram25_run : box23791_7_gram24_left.bind (run row23791Orientation.signs 4 0xb287876171607620) = box23791_7_gram25_run0 :=
  box23791_7_gram25_run0_eq

private def box23791_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram25_run0 0 0 1 2 (69521482537192) false).map Grid.toRows)
private def box23791_7_gram25_left : Option (Grid 12) := box23791_7_gram25_leftRows.map Grid.ofRows
private theorem box23791_7_gram25_left_eq : splitChild? row23791Orientation.signs box23791_7_gram25_run0 0 0 1 2 (69521482537192) false = box23791_7_gram25_left := by decide +kernel

private def box23791_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram25_run0 0 0 1 2 (69521482537192) true).map Grid.toRows)
private def box23791_7_gram25_right : Option (Grid 12) := box23791_7_gram25_rightRows.map Grid.ofRows
private theorem box23791_7_gram25_right_eq : splitChild? row23791Orientation.signs box23791_7_gram25_run0 0 0 1 2 (69521482537192) true = box23791_7_gram25_right := by decide +kernel

private def box23791_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram25_left.bind (run row23791Orientation.signs 20 0x71b4b1828132b271746182616421716021607620b18260528132b271826132515021712061204210))).map Grid.toRows)
private def box23791_7_gram26_run0 : Option (Grid 12) := box23791_7_gram26_run0Rows.map Grid.ofRows
private theorem box23791_7_gram26_run0_eq : (box23791_7_gram25_left.bind (run row23791Orientation.signs 20 0x71b4b1828132b271746182616421716021607620b18260528132b271826132515021712061204210)) = box23791_7_gram26_run0 := by decide +kernel

private theorem box23791_7_gram26_run : box23791_7_gram25_left.bind (run row23791Orientation.signs 20 0x71b4b1828132b271746182616421716021607620b18260528132b271826132515021712061204210) = box23791_7_gram26_run0 :=
  box23791_7_gram26_run0_eq

def box23791_7_gram26 : Tree 12 := .close 20 0x71b4b1828132b271746182616421716021607620b18260528132b271826132515021712061204210
private theorem box23791_7_gram26_checked : box23791_7_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram26_run (by decide +kernel)

private def box23791_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram25_right.bind (run row23791Orientation.signs 31 0x71b4b18484b2b1828261745171b4b273b382b1828132548184217460b273b382853282616410b28761526052873275328132428182615021732071203210))).map Grid.toRows)
private def box23791_7_gram27_run0 : Option (Grid 12) := box23791_7_gram27_run0Rows.map Grid.ofRows
private theorem box23791_7_gram27_run0_eq : (box23791_7_gram25_right.bind (run row23791Orientation.signs 31 0x71b4b18484b2b1828261745171b4b273b382b1828132548184217460b273b382853282616410b28761526052873275328132428182615021732071203210)) = box23791_7_gram27_run0 := by decide +kernel

private theorem box23791_7_gram27_run : box23791_7_gram25_right.bind (run row23791Orientation.signs 31 0x71b4b18484b2b1828261745171b4b273b382b1828132548184217460b273b382853282616410b28761526052873275328132428182615021732071203210) = box23791_7_gram27_run0 :=
  box23791_7_gram27_run0_eq

def box23791_7_gram27 : Tree 12 := .close 31 0x71b4b18484b2b1828261745171b4b273b382b1828132548184217460b273b382853282616410b28761526052873275328132428182615021732071203210
private theorem box23791_7_gram27_checked : box23791_7_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram27_run (by decide +kernel)

def box23791_7_gram25 : Tree 12 := .split 4 0xb287876171607620 1 2 (69521482537192) box23791_7_gram26 box23791_7_gram27
private theorem box23791_7_gram25_checked : box23791_7_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram25_run box23791_7_gram25_left_eq box23791_7_gram25_right_eq box23791_7_gram26_checked box23791_7_gram27_checked

private def box23791_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram24_right.bind (run row23791Orientation.signs 1 0xb287))).map Grid.toRows)
private def box23791_7_gram28_run0 : Option (Grid 12) := box23791_7_gram28_run0Rows.map Grid.ofRows
private theorem box23791_7_gram28_run0_eq : (box23791_7_gram24_right.bind (run row23791Orientation.signs 1 0xb287)) = box23791_7_gram28_run0 := by decide +kernel

private theorem box23791_7_gram28_run : box23791_7_gram24_right.bind (run row23791Orientation.signs 1 0xb287) = box23791_7_gram28_run0 :=
  box23791_7_gram28_run0_eq

private def box23791_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram28_run0 0 0 1 2 (69521482537192) false).map Grid.toRows)
private def box23791_7_gram28_left : Option (Grid 12) := box23791_7_gram28_leftRows.map Grid.ofRows
private theorem box23791_7_gram28_left_eq : splitChild? row23791Orientation.signs box23791_7_gram28_run0 0 0 1 2 (69521482537192) false = box23791_7_gram28_left := by decide +kernel

private def box23791_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram28_run0 0 0 1 2 (69521482537192) true).map Grid.toRows)
private def box23791_7_gram28_right : Option (Grid 12) := box23791_7_gram28_rightRows.map Grid.ofRows
private theorem box23791_7_gram28_right_eq : splitChild? row23791Orientation.signs box23791_7_gram28_run0 0 0 1 2 (69521482537192) true = box23791_7_gram28_right := by decide +kernel

private def box23791_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram28_left.bind (run row23791Orientation.signs 20 0xb382b372b281b2718261732171b4b184b1828132b271746182613251762184216421712061204210))).map Grid.toRows)
private def box23791_7_gram29_run0 : Option (Grid 12) := box23791_7_gram29_run0Rows.map Grid.ofRows
private theorem box23791_7_gram29_run0_eq : (box23791_7_gram28_left.bind (run row23791Orientation.signs 20 0xb382b372b281b2718261732171b4b184b1828132b271746182613251762184216421712061204210)) = box23791_7_gram29_run0 := by decide +kernel

private theorem box23791_7_gram29_run : box23791_7_gram28_left.bind (run row23791Orientation.signs 20 0xb382b372b281b2718261732171b4b184b1828132b271746182613251762184216421712061204210) = box23791_7_gram29_run0 :=
  box23791_7_gram29_run0_eq

def box23791_7_gram29 : Tree 12 := .close 20 0xb382b372b281b2718261732171b4b184b1828132b271746182613251762184216421712061204210
private theorem box23791_7_gram29_checked : box23791_7_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram29_run (by decide +kernel)

private def box23791_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram28_right.bind (run row23791Orientation.signs 32 0x64a7a69797a49463975343b2b38273829562753287b176b174b164b1b68174816481b2814281b2719231762173214321948042b771b4b1849283b27384b2b382b1829162813243818261806192317460641042b791869283b2739863b3826352615260528132b27182617621732153215021732071203210))).map Grid.toRows)
private def box23791_7_gram30_run0 : Option (Grid 12) := box23791_7_gram30_run0Rows.map Grid.ofRows
private theorem box23791_7_gram30_run0_eq : (box23791_7_gram28_right.bind (run row23791Orientation.signs 32 0x64a7a69797a49463975343b2b38273829562753287b176b174b164b1b68174816481b2814281b2719231762173214321948042b771b4b1849283b27384b2b382b1829162813243818261806192317460641042b791869283b2739863b3826352615260528132b27182617621732153215021732071203210)) = box23791_7_gram30_run0 := by decide +kernel

private def box23791_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram30_run0.bind (run row23791Orientation.signs 28 0x64a7a69797a49463975343b2b38273829562753287b176b174b164b1b68174816481b2814281b2719231762173214321948042b771b4b184))).map Grid.toRows)
private def box23791_7_gram30_run32 : Option (Grid 12) := box23791_7_gram30_run32Rows.map Grid.ofRows
private theorem box23791_7_gram30_run32_eq : (box23791_7_gram30_run0.bind (run row23791Orientation.signs 28 0x64a7a69797a49463975343b2b38273829562753287b176b174b164b1b68174816481b2814281b2719231762173214321948042b771b4b184)) = box23791_7_gram30_run32 := by decide +kernel

private theorem box23791_7_gram30_run : box23791_7_gram28_right.bind (run row23791Orientation.signs 60 0x64a7a69797a49463975343b2b38273829562753287b176b174b164b1b68174816481b2814281b2719231762173214321948042b771b4b1849283b27384b2b382b1829162813243818261806192317460641042b791869283b2739863b3826352615260528132b27182617621732153215021732071203210) = box23791_7_gram30_run32 :=
  run_from_eq row23791Orientation.signs 32 28 0x64a7a69797a49463975343b2b38273829562753287b176b174b164b1b68174816481b2814281b2719231762173214321948042b771b4b1849283b27384b2b382b1829162813243818261806192317460641042b791869283b2739863b3826352615260528132b27182617621732153215021732071203210 box23791_7_gram30_run0_eq (box23791_7_gram30_run32_eq)

def box23791_7_gram30 : Tree 12 := .close 60 0x64a7a69797a49463975343b2b38273829562753287b176b174b164b1b68174816481b2814281b2719231762173214321948042b771b4b1849283b27384b2b382b1829162813243818261806192317460641042b791869283b2739863b3826352615260528132b27182617621732153215021732071203210
private theorem box23791_7_gram30_checked : box23791_7_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram30_run (by decide +kernel)

def box23791_7_gram28 : Tree 12 := .split 1 0xb287 1 2 (69521482537192) box23791_7_gram29 box23791_7_gram30
private theorem box23791_7_gram28_checked : box23791_7_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram28_run box23791_7_gram28_left_eq box23791_7_gram28_right_eq box23791_7_gram29_checked box23791_7_gram30_checked

def box23791_7_gram24 : Tree 12 := .split 13 0x8132648182613210b18461522160605281328421502142103210 0 7 (142081124375397) box23791_7_gram25 box23791_7_gram28
private theorem box23791_7_gram24_checked : box23791_7_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram24_run box23791_7_gram24_left_eq box23791_7_gram24_right_eq box23791_7_gram25_checked box23791_7_gram28_checked

private def box23791_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram23_right.bind (run row23791Orientation.signs 32 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321502121307120321091869283b2739863b382916263526152853281328261732153212130712032109283b2739863b382635261528132826192317321532191602130712032109186b2739863b38263526152813282617321213071203210b2876152605287328132826187217321502121307320712032106152813221303210))).map Grid.toRows)
private def box23791_7_gram31_run0 : Option (Grid 12) := box23791_7_gram31_run0Rows.map Grid.ofRows
private theorem box23791_7_gram31_run0_eq : (box23791_7_gram23_right.bind (run row23791Orientation.signs 32 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321502121307120321091869283b2739863b382916263526152853281328261732153212130712032109283b2739863b382635261528132826192317321532191602130712032109186b2739863b38263526152813282617321213071203210b2876152605287328132826187217321502121307320712032106152813221303210)) = box23791_7_gram31_run0 := by decide +kernel

private def box23791_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram31_run0.bind (run row23791Orientation.signs 32 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321502121307120321091869283b2739863b382916263526152853281328261732153212130712032109283b2739863b38263526152813282619231732153219160))).map Grid.toRows)
private def box23791_7_gram31_run32 : Option (Grid 12) := box23791_7_gram31_run32Rows.map Grid.ofRows
private theorem box23791_7_gram31_run32_eq : (box23791_7_gram31_run0.bind (run row23791Orientation.signs 32 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321502121307120321091869283b2739863b382916263526152853281328261732153212130712032109283b2739863b38263526152813282619231732153219160)) = box23791_7_gram31_run32 := by decide +kernel

private def box23791_7_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram31_run32.bind (run row23791Orientation.signs 32 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321))).map Grid.toRows)
private def box23791_7_gram31_run64 : Option (Grid 12) := box23791_7_gram31_run64Rows.map Grid.ofRows
private theorem box23791_7_gram31_run64_eq : (box23791_7_gram31_run32.bind (run row23791Orientation.signs 32 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321)) = box23791_7_gram31_run64 := by decide +kernel

private def box23791_7_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram31_run64.bind (run row23791Orientation.signs 32 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b273))).map Grid.toRows)
private def box23791_7_gram31_run96 : Option (Grid 12) := box23791_7_gram31_run96Rows.map Grid.ofRows
private theorem box23791_7_gram31_run96_eq : (box23791_7_gram31_run64.bind (run row23791Orientation.signs 32 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b273)) = box23791_7_gram31_run96 := by decide +kernel

private def box23791_7_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram31_run96.bind (run row23791Orientation.signs 27 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184))).map Grid.toRows)
private def box23791_7_gram31_run128 : Option (Grid 12) := box23791_7_gram31_run128Rows.map Grid.ofRows
private theorem box23791_7_gram31_run128_eq : (box23791_7_gram31_run96.bind (run row23791Orientation.signs 27 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184)) = box23791_7_gram31_run128 := by decide +kernel

private theorem box23791_7_gram31_run : box23791_7_gram23_right.bind (run row23791Orientation.signs 155 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321502121307120321091869283b2739863b382916263526152853281328261732153212130712032109283b2739863b382635261528132826192317321532191602130712032109186b2739863b38263526152813282617321213071203210b2876152605287328132826187217321502121307320712032106152813221303210) = box23791_7_gram31_run128 :=
  run_from_eq row23791Orientation.signs 32 123 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321502121307120321091869283b2739863b382916263526152853281328261732153212130712032109283b2739863b382635261528132826192317321532191602130712032109186b2739863b38263526152813282617321213071203210b2876152605287328132826187217321502121307320712032106152813221303210 box23791_7_gram31_run0_eq (run_from_eq row23791Orientation.signs 32 91 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321502121307120321091869283b2739863b382916263526152853281328261732153212130712032109283b2739863b38263526152813282619231732153219160 box23791_7_gram31_run32_eq (run_from_eq row23791Orientation.signs 32 59 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321 box23791_7_gram31_run64_eq (run_from_eq row23791Orientation.signs 32 27 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b273 box23791_7_gram31_run96_eq (box23791_7_gram31_run128_eq))))

def box23791_7_gram31 : Tree 12 := .close 155 0x876187417641872164909460746074a994a771b497a4b184975384b27532b13274816481428140619431762173216490948071b4b184b27384b243b2b382b1829162813287b1648142818261923174802130712032109186b184b27387b284b2b382b1829162605287328132803284b192319283b2739863b382b182916263526152826180614251923173215321502121307120321091869283b2739863b38291626352615260528132548142818261923173215321502121307120321091869283b2739863b382916263526152853281328261732153212130712032109283b2739863b382635261528132826192317321532191602130712032109186b2739863b38263526152813282617321213071203210b2876152605287328132826187217321502121307320712032106152813221303210
private theorem box23791_7_gram31_checked : box23791_7_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram31_run (by decide +kernel)

def box23791_7_gram23 : Tree 12 := .split 0 0x0 1 2 (82969764997616) box23791_7_gram24 box23791_7_gram31
private theorem box23791_7_gram23_checked : box23791_7_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram23_run box23791_7_gram23_left_eq box23791_7_gram23_right_eq box23791_7_gram24_checked box23791_7_gram31_checked

private theorem box23791_7_gram32_run : box23791_7_gram22_right.bind (run row23791Orientation.signs 0 0x0) = box23791_7_gram22_right :=
  run_from_zero row23791Orientation.signs 0 box23791_7_gram22_right

private def box23791_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram22_right 0 0 1 2 (82969764997616) false).map Grid.toRows)
private def box23791_7_gram32_left : Option (Grid 12) := box23791_7_gram32_leftRows.map Grid.ofRows
private theorem box23791_7_gram32_left_eq : splitChild? row23791Orientation.signs box23791_7_gram22_right 0 0 1 2 (82969764997616) false = box23791_7_gram32_left := by decide +kernel

private def box23791_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram22_right 0 0 1 2 (82969764997616) true).map Grid.toRows)
private def box23791_7_gram32_right : Option (Grid 12) := box23791_7_gram32_rightRows.map Grid.ofRows
private theorem box23791_7_gram32_right_eq : splitChild? row23791Orientation.signs box23791_7_gram22_right 0 0 1 2 (82969764997616) true = box23791_7_gram32_right := by decide +kernel

private def box23791_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram32_left.bind (run row23791Orientation.signs 22 0x813282616152813282613210b287813282617621216032106152605250212160605281325021712042103210))).map Grid.toRows)
private def box23791_7_gram33_run0 : Option (Grid 12) := box23791_7_gram33_run0Rows.map Grid.ofRows
private theorem box23791_7_gram33_run0_eq : (box23791_7_gram32_left.bind (run row23791Orientation.signs 22 0x813282616152813282613210b287813282617621216032106152605250212160605281325021712042103210)) = box23791_7_gram33_run0 := by decide +kernel

private theorem box23791_7_gram33_run : box23791_7_gram32_left.bind (run row23791Orientation.signs 22 0x813282616152813282613210b287813282617621216032106152605250212160605281325021712042103210) = box23791_7_gram33_run0 :=
  box23791_7_gram33_run0_eq

private def box23791_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram33_run0 0 0 0 7 (185189288387783) false).map Grid.toRows)
private def box23791_7_gram33_left : Option (Grid 12) := box23791_7_gram33_leftRows.map Grid.ofRows
private theorem box23791_7_gram33_left_eq : splitChild? row23791Orientation.signs box23791_7_gram33_run0 0 0 0 7 (185189288387783) false = box23791_7_gram33_left := by decide +kernel

private def box23791_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram33_run0 0 0 0 7 (185189288387783) true).map Grid.toRows)
private def box23791_7_gram33_right : Option (Grid 12) := box23791_7_gram33_rightRows.map Grid.ofRows
private theorem box23791_7_gram33_right_eq : splitChild? row23791Orientation.signs box23791_7_gram33_run0 0 0 0 7 (185189288387783) true = box23791_7_gram33_right := by decide +kernel

private def box23791_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram33_left.bind (run row23791Orientation.signs 32 0xb184b18284b1b27142b7b184b18284b1b271b184b18284b1b271b184b18284b1b271b184b18284b1b2717160b184b18284b1b27176217160b184b18284b1b27176217160b184b18284b1b27176217160b184))).map Grid.toRows)
private def box23791_7_gram34_run0 : Option (Grid 12) := box23791_7_gram34_run0Rows.map Grid.ofRows
private theorem box23791_7_gram34_run0_eq : (box23791_7_gram33_left.bind (run row23791Orientation.signs 32 0xb184b18284b1b27142b7b184b18284b1b271b184b18284b1b271b184b18284b1b271b184b18284b1b2717160b184b18284b1b27176217160b184b18284b1b27176217160b184b18284b1b27176217160b184)) = box23791_7_gram34_run0 := by decide +kernel

private def box23791_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram34_run0.bind (run row23791Orientation.signs 9 0xb184b18284b1b27142b7b184b18284b1b271))).map Grid.toRows)
private def box23791_7_gram34_run32 : Option (Grid 12) := box23791_7_gram34_run32Rows.map Grid.ofRows
private theorem box23791_7_gram34_run32_eq : (box23791_7_gram34_run0.bind (run row23791Orientation.signs 9 0xb184b18284b1b27142b7b184b18284b1b271)) = box23791_7_gram34_run32 := by decide +kernel

private theorem box23791_7_gram34_run : box23791_7_gram33_left.bind (run row23791Orientation.signs 41 0xb184b18284b1b27142b7b184b18284b1b271b184b18284b1b271b184b18284b1b271b184b18284b1b2717160b184b18284b1b27176217160b184b18284b1b27176217160b184b18284b1b27176217160b184) = box23791_7_gram34_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0xb184b18284b1b27142b7b184b18284b1b271b184b18284b1b271b184b18284b1b271b184b18284b1b2717160b184b18284b1b27176217160b184b18284b1b27176217160b184b18284b1b27176217160b184 box23791_7_gram34_run0_eq (box23791_7_gram34_run32_eq)

private def box23791_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram34_run32 0 0 1 2 (69521482537192) false).map Grid.toRows)
private def box23791_7_gram34_left : Option (Grid 12) := box23791_7_gram34_leftRows.map Grid.ofRows
private theorem box23791_7_gram34_left_eq : splitChild? row23791Orientation.signs box23791_7_gram34_run32 0 0 1 2 (69521482537192) false = box23791_7_gram34_left := by decide +kernel

private def box23791_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram34_run32 0 0 1 2 (69521482537192) true).map Grid.toRows)
private def box23791_7_gram34_right : Option (Grid 12) := box23791_7_gram34_rightRows.map Grid.ofRows
private theorem box23791_7_gram34_right_eq : splitChild? row23791Orientation.signs box23791_7_gram34_run32 0 0 1 2 (69521482537192) true = box23791_7_gram34_right := by decide +kernel

private def box23791_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram34_left.bind (run row23791Orientation.signs 18 0xb072b281b2718261b087b18487b284b28132b27187618261b06180613251762171606120))).map Grid.toRows)
private def box23791_7_gram35_run0 : Option (Grid 12) := box23791_7_gram35_run0Rows.map Grid.ofRows
private theorem box23791_7_gram35_run0_eq : (box23791_7_gram34_left.bind (run row23791Orientation.signs 18 0xb072b281b2718261b087b18487b284b28132b27187618261b06180613251762171606120)) = box23791_7_gram35_run0 := by decide +kernel

private theorem box23791_7_gram35_run : box23791_7_gram34_left.bind (run row23791Orientation.signs 18 0xb072b281b2718261b087b18487b284b28132b27187618261b06180613251762171606120) = box23791_7_gram35_run0 :=
  box23791_7_gram35_run0_eq

def box23791_7_gram35 : Tree 12 := .close 18 0xb072b281b2718261b087b18487b284b28132b27187618261b06180613251762171606120
private theorem box23791_7_gram35_checked : box23791_7_gram35.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram35_run (by decide +kernel)

private def box23791_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram34_right.bind (run row23791Orientation.signs 30 0xb372b281b2718261732171b4b18484b2b3827382b182813274814281876182617460641042b7b27387b284b2b38261528132b2718261732171203210))).map Grid.toRows)
private def box23791_7_gram36_run0 : Option (Grid 12) := box23791_7_gram36_run0Rows.map Grid.ofRows
private theorem box23791_7_gram36_run0_eq : (box23791_7_gram34_right.bind (run row23791Orientation.signs 30 0xb372b281b2718261732171b4b18484b2b3827382b182813274814281876182617460641042b7b27387b284b2b38261528132b2718261732171203210)) = box23791_7_gram36_run0 := by decide +kernel

private theorem box23791_7_gram36_run : box23791_7_gram34_right.bind (run row23791Orientation.signs 30 0xb372b281b2718261732171b4b18484b2b3827382b182813274814281876182617460641042b7b27387b284b2b38261528132b2718261732171203210) = box23791_7_gram36_run0 :=
  box23791_7_gram36_run0_eq

def box23791_7_gram36 : Tree 12 := .close 30 0xb372b281b2718261732171b4b18484b2b3827382b182813274814281876182617460641042b7b27387b284b2b38261528132b2718261732171203210
private theorem box23791_7_gram36_checked : box23791_7_gram36.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram36_run (by decide +kernel)

def box23791_7_gram34 : Tree 12 := .split 41 0xb184b18284b1b27142b7b184b18284b1b271b184b18284b1b271b184b18284b1b271b184b18284b1b2717160b184b18284b1b27176217160b184b18284b1b27176217160b184b18284b1b27176217160b184 1 2 (69521482537192) box23791_7_gram35 box23791_7_gram36
private theorem box23791_7_gram34_checked : box23791_7_gram34.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram34_run box23791_7_gram34_left_eq box23791_7_gram34_right_eq box23791_7_gram35_checked box23791_7_gram36_checked

private def box23791_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram33_right.bind (run row23791Orientation.signs 21 0x82b7872182b78132872182b7872182b7813287617621716082b761758761762171606175762171607620))).map Grid.toRows)
private def box23791_7_gram37_run0 : Option (Grid 12) := box23791_7_gram37_run0Rows.map Grid.ofRows
private theorem box23791_7_gram37_run0_eq : (box23791_7_gram33_right.bind (run row23791Orientation.signs 21 0x82b7872182b78132872182b7872182b7813287617621716082b761758761762171606175762171607620)) = box23791_7_gram37_run0 := by decide +kernel

private theorem box23791_7_gram37_run : box23791_7_gram33_right.bind (run row23791Orientation.signs 21 0x82b7872182b78132872182b7872182b7813287617621716082b761758761762171606175762171607620) = box23791_7_gram37_run0 :=
  box23791_7_gram37_run0_eq

def box23791_7_gram37 : Tree 12 := .close 21 0x82b7872182b78132872182b7872182b7813287617621716082b761758761762171606175762171607620
private theorem box23791_7_gram37_checked : box23791_7_gram37.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram37_run (by decide +kernel)

def box23791_7_gram33 : Tree 12 := .split 22 0x813282616152813282613210b287813282617621216032106152605250212160605281325021712042103210 0 7 (185189288387783) box23791_7_gram34 box23791_7_gram37
private theorem box23791_7_gram33_checked : box23791_7_gram33.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box23791_7_gram33_run box23791_7_gram33_left_eq box23791_7_gram33_right_eq box23791_7_gram34_checked box23791_7_gram37_checked

private def box23791_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram32_right.bind (run row23791Orientation.signs 32 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2b38273824281826142517621b27387b2b38261526052813284b15481826173215021213071203210b184b273b382b182615285328132b273b38282617321213071203210b273b382615221303210b273b38284328132826142517321213071203210b28761528132548187618561826176212130712032106152213073203210))).map Grid.toRows)
private def box23791_7_gram38_run0 : Option (Grid 12) := box23791_7_gram38_run0Rows.map Grid.ofRows
private theorem box23791_7_gram38_run0_eq : (box23791_7_gram32_right.bind (run row23791Orientation.signs 32 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2b38273824281826142517621b27387b2b38261526052813284b15481826173215021213071203210b184b273b382b182615285328132b273b38282617321213071203210b273b382615221303210b273b38284328132826142517321213071203210b28761528132548187618561826176212130712032106152213073203210)) = box23791_7_gram38_run0 := by decide +kernel

private def box23791_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram38_run0.bind (run row23791Orientation.signs 32 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2b38273824281826142517621b27387b2b38261526052813284b15481826173215021213071203210b184b273b382b182615285328132b273b382826173212130))).map Grid.toRows)
private def box23791_7_gram38_run32 : Option (Grid 12) := box23791_7_gram38_run32Rows.map Grid.ofRows
private theorem box23791_7_gram38_run32_eq : (box23791_7_gram38_run0.bind (run row23791Orientation.signs 32 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2b38273824281826142517621b27387b2b38261526052813284b15481826173215021213071203210b184b273b382b182615285328132b273b382826173212130)) = box23791_7_gram38_run32 := by decide +kernel

private def box23791_7_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram38_run32.bind (run row23791Orientation.signs 27 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2))).map Grid.toRows)
private def box23791_7_gram38_run64 : Option (Grid 12) := box23791_7_gram38_run64Rows.map Grid.ofRows
private theorem box23791_7_gram38_run64_eq : (box23791_7_gram38_run32.bind (run row23791Orientation.signs 27 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2)) = box23791_7_gram38_run64 := by decide +kernel

private theorem box23791_7_gram38_run : box23791_7_gram32_right.bind (run row23791Orientation.signs 91 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2b38273824281826142517621b27387b2b38261526052813284b15481826173215021213071203210b184b273b382b182615285328132b273b38282617321213071203210b273b382615221303210b273b38284328132826142517321213071203210b28761528132548187618561826176212130712032106152213073203210) = box23791_7_gram38_run64 :=
  run_from_eq row23791Orientation.signs 32 59 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2b38273824281826142517621b27387b2b38261526052813284b15481826173215021213071203210b184b273b382b182615285328132b273b38282617321213071203210b273b382615221303210b273b38284328132826142517321213071203210b28761528132548187618561826176212130712032106152213073203210 box23791_7_gram38_run0_eq (run_from_eq row23791Orientation.signs 32 27 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2b38273824281826142517621b27387b2b38261526052813284b15481826173215021213071203210b184b273b382b182615285328132b273b382826173212130 box23791_7_gram38_run32_eq (box23791_7_gram38_run64_eq))

private def box23791_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram38_run64 0 0 0 7 (185189288387783) false).map Grid.toRows)
private def box23791_7_gram38_left : Option (Grid 12) := box23791_7_gram38_leftRows.map Grid.ofRows
private theorem box23791_7_gram38_left_eq : splitChild? row23791Orientation.signs box23791_7_gram38_run64 0 0 0 7 (185189288387783) false = box23791_7_gram38_left := by decide +kernel

private def box23791_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_7_gram38_run64 0 0 0 7 (185189288387783) true).map Grid.toRows)
private def box23791_7_gram38_right : Option (Grid 12) := box23791_7_gram38_rightRows.map Grid.ofRows
private theorem box23791_7_gram38_right_eq : splitChild? row23791Orientation.signs box23791_7_gram38_run64 0 0 0 7 (185189288387783) true = box23791_7_gram38_right := by decide +kernel

private def box23791_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram38_left.bind (run row23791Orientation.signs 12 0x764074a994a797a464817461406176216490976094607120))).map Grid.toRows)
private def box23791_7_gram39_run0 : Option (Grid 12) := box23791_7_gram39_run0Rows.map Grid.ofRows
private theorem box23791_7_gram39_run0_eq : (box23791_7_gram38_left.bind (run row23791Orientation.signs 12 0x764074a994a797a464817461406176216490976094607120)) = box23791_7_gram39_run0 := by decide +kernel

private theorem box23791_7_gram39_run : box23791_7_gram38_left.bind (run row23791Orientation.signs 12 0x764074a994a797a464817461406176216490976094607120) = box23791_7_gram39_run0 :=
  box23791_7_gram39_run0_eq

def box23791_7_gram39 : Tree 12 := .close 12 0x764074a994a797a464817461406176216490976094607120
private theorem box23791_7_gram39_checked : box23791_7_gram39.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box23791_7_gram39_run (by decide +kernel)

private def box23791_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_7_gram38_right.bind (run row23791Orientation.signs 4 0x32b7b283b3727320))).map Grid.toRows)
private def box23791_7_gram40_run0 : Option (Grid 12) := box23791_7_gram40_run0Rows.map Grid.ofRows
private theorem box23791_7_gram40_run0_eq : (box23791_7_gram38_right.bind (run row23791Orientation.signs 4 0x32b7b283b3727320)) = box23791_7_gram40_run0 := by decide +kernel

private theorem box23791_7_gram40_run : box23791_7_gram38_right.bind (run row23791Orientation.signs 4 0x32b7b283b3727320) = box23791_7_gram40_run0 :=
  box23791_7_gram40_run0_eq

def box23791_7_gram40 : Tree 12 := .close 4 0x32b7b283b3727320
private theorem box23791_7_gram40_checked : box23791_7_gram40.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box23791_7_gram40_run (by decide +kernel)

def box23791_7_gram38 : Tree 12 := .split 91 0xb27384b273826481428140616490b27387b284b2b38264814281406164909460b27384b2b38273826481428187b284b24281b27384b2b38273824281826142517621b27387b2b38261526052813284b15481826173215021213071203210b184b273b382b182615285328132b273b38282617321213071203210b273b382615221303210b273b38284328132826142517321213071203210b28761528132548187618561826176212130712032106152213073203210 0 7 (185189288387783) box23791_7_gram39 box23791_7_gram40
private theorem box23791_7_gram38_checked : box23791_7_gram38.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram38_run box23791_7_gram38_left_eq box23791_7_gram38_right_eq box23791_7_gram39_checked box23791_7_gram40_checked

def box23791_7_gram32 : Tree 12 := .split 0 0x0 1 2 (82969764997616) box23791_7_gram33 box23791_7_gram38
private theorem box23791_7_gram32_checked : box23791_7_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram32_run box23791_7_gram32_left_eq box23791_7_gram32_right_eq box23791_7_gram33_checked box23791_7_gram38_checked

def box23791_7_gram22 : Tree 12 := .split 7 0x2130321021303210216021303210 0 7 (163635206381590) box23791_7_gram23 box23791_7_gram32
theorem box23791_7_gram22_checked : box23791_7_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_7_gram22_run box23791_7_gram22_left_eq box23791_7_gram22_right_eq box23791_7_gram23_checked box23791_7_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
