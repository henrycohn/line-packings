module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box08.Bounds

/-! # Gram checks for row 23791 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram0_left.bind (run row23791Orientation.signs 8 0x80328061213032107082615221303210))).map Grid.toRows)
private def box23791_8_gram1_run0 : Option (Grid 12) := box23791_8_gram1_run0Rows.map Grid.ofRows
private theorem box23791_8_gram1_run0_eq : (box23791_8_gram0_left.bind (run row23791Orientation.signs 8 0x80328061213032107082615221303210)) = box23791_8_gram1_run0 := by decide +kernel

private theorem box23791_8_gram1_run : box23791_8_gram0_left.bind (run row23791Orientation.signs 8 0x80328061213032107082615221303210) = box23791_8_gram1_run0 :=
  box23791_8_gram1_run0_eq

private def box23791_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram1_run0 0 0 0 7 (78615894699827) false).map Grid.toRows)
private def box23791_8_gram1_left : Option (Grid 12) := box23791_8_gram1_leftRows.map Grid.ofRows
private theorem box23791_8_gram1_left_eq : splitChild? row23791Orientation.signs box23791_8_gram1_run0 0 0 0 7 (78615894699827) false = box23791_8_gram1_left := by decide +kernel

private def box23791_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram1_run0 0 0 0 7 (78615894699827) true).map Grid.toRows)
private def box23791_8_gram1_right : Option (Grid 12) := box23791_8_gram1_rightRows.map Grid.ofRows
private theorem box23791_8_gram1_right_eq : splitChild? row23791Orientation.signs box23791_8_gram1_run0 0 0 0 7 (78615894699827) true = box23791_8_gram1_right := by decide +kernel

private def box23791_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram1_left.bind (run row23791Orientation.signs 32 0x97a5a541a597a17671a4a562a16254707160743021303210a697a297927673954382756250626152425174808470547097602160213076203210607250727562706284b18761769071809760b1848072607276818761847097507130872076207320))).map Grid.toRows)
private def box23791_8_gram2_run0 : Option (Grid 12) := box23791_8_gram2_run0Rows.map Grid.ofRows
private theorem box23791_8_gram2_run0_eq : (box23791_8_gram1_left.bind (run row23791Orientation.signs 32 0x97a5a541a597a17671a4a562a16254707160743021303210a697a297927673954382756250626152425174808470547097602160213076203210607250727562706284b18761769071809760b1848072607276818761847097507130872076207320)) = box23791_8_gram2_run0 := by decide +kernel

private def box23791_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram2_run0.bind (run row23791Orientation.signs 17 0x97a5a541a597a17671a4a562a16254707160743021303210a697a297927673954382))).map Grid.toRows)
private def box23791_8_gram2_run32 : Option (Grid 12) := box23791_8_gram2_run32Rows.map Grid.ofRows
private theorem box23791_8_gram2_run32_eq : (box23791_8_gram2_run0.bind (run row23791Orientation.signs 17 0x97a5a541a597a17671a4a562a16254707160743021303210a697a297927673954382)) = box23791_8_gram2_run32 := by decide +kernel

private theorem box23791_8_gram2_run : box23791_8_gram1_left.bind (run row23791Orientation.signs 49 0x97a5a541a597a17671a4a562a16254707160743021303210a697a297927673954382756250626152425174808470547097602160213076203210607250727562706284b18761769071809760b1848072607276818761847097507130872076207320) = box23791_8_gram2_run32 :=
  run_from_eq row23791Orientation.signs 32 17 0x97a5a541a597a17671a4a562a16254707160743021303210a697a297927673954382756250626152425174808470547097602160213076203210607250727562706284b18761769071809760b1848072607276818761847097507130872076207320 box23791_8_gram2_run0_eq (box23791_8_gram2_run32_eq)

def box23791_8_gram2 : Tree 12 := .close 49 0x97a5a541a597a17671a4a562a16254707160743021303210a697a297927673954382756250626152425174808470547097602160213076203210607250727562706284b18761769071809760b1848072607276818761847097507130872076207320
private theorem box23791_8_gram2_checked : box23791_8_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram2_run (by decide +kernel)

private theorem box23791_8_gram3_run : box23791_8_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_8_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_8_gram1_right

private def box23791_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram1_right 0 0 1 2 (83770129715390) false).map Grid.toRows)
private def box23791_8_gram3_left : Option (Grid 12) := box23791_8_gram3_leftRows.map Grid.ofRows
private theorem box23791_8_gram3_left_eq : splitChild? row23791Orientation.signs box23791_8_gram1_right 0 0 1 2 (83770129715390) false = box23791_8_gram3_left := by decide +kernel

private def box23791_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram1_right 0 0 1 2 (83770129715390) true).map Grid.toRows)
private def box23791_8_gram3_right : Option (Grid 12) := box23791_8_gram3_rightRows.map Grid.ofRows
private theorem box23791_8_gram3_right_eq : splitChild? row23791Orientation.signs box23791_8_gram1_right 0 0 1 2 (83770129715390) true = box23791_8_gram3_right := by decide +kernel

private def box23791_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram3_left.bind (run row23791Orientation.signs 22 0x8132826132106152605281326481548182615021216032106152605281328261502121606052502161203210))).map Grid.toRows)
private def box23791_8_gram4_run0 : Option (Grid 12) := box23791_8_gram4_run0Rows.map Grid.ofRows
private theorem box23791_8_gram4_run0_eq : (box23791_8_gram3_left.bind (run row23791Orientation.signs 22 0x8132826132106152605281326481548182615021216032106152605281328261502121606052502161203210)) = box23791_8_gram4_run0 := by decide +kernel

private theorem box23791_8_gram4_run : box23791_8_gram3_left.bind (run row23791Orientation.signs 22 0x8132826132106152605281326481548182615021216032106152605281328261502121606052502161203210) = box23791_8_gram4_run0 :=
  box23791_8_gram4_run0_eq

private def box23791_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram4_run0 0 0 0 7 (100032037733853) false).map Grid.toRows)
private def box23791_8_gram4_left : Option (Grid 12) := box23791_8_gram4_leftRows.map Grid.ofRows
private theorem box23791_8_gram4_left_eq : splitChild? row23791Orientation.signs box23791_8_gram4_run0 0 0 0 7 (100032037733853) false = box23791_8_gram4_left := by decide +kernel

private def box23791_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram4_run0 0 0 0 7 (100032037733853) true).map Grid.toRows)
private def box23791_8_gram4_right : Option (Grid 12) := box23791_8_gram4_rightRows.map Grid.ofRows
private theorem box23791_8_gram4_right_eq : splitChild? row23791Orientation.signs box23791_8_gram4_run0 0 0 0 7 (100032037733853) true = box23791_8_gram4_right := by decide +kernel

private def box23791_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram4_left.bind (run row23791Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23791_8_gram5_run0 : Option (Grid 12) := box23791_8_gram5_run0Rows.map Grid.ofRows
private theorem box23791_8_gram5_run0_eq : (box23791_8_gram4_left.bind (run row23791Orientation.signs 1 0x7620)) = box23791_8_gram5_run0 := by decide +kernel

private theorem box23791_8_gram5_run : box23791_8_gram4_left.bind (run row23791Orientation.signs 1 0x7620) = box23791_8_gram5_run0 :=
  box23791_8_gram5_run0_eq

private def box23791_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram5_run0 0 0 1 2 (70422247599544) false).map Grid.toRows)
private def box23791_8_gram5_left : Option (Grid 12) := box23791_8_gram5_leftRows.map Grid.ofRows
private theorem box23791_8_gram5_left_eq : splitChild? row23791Orientation.signs box23791_8_gram5_run0 0 0 1 2 (70422247599544) false = box23791_8_gram5_left := by decide +kernel

private def box23791_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram5_run0 0 0 1 2 (70422247599544) true).map Grid.toRows)
private def box23791_8_gram5_right : Option (Grid 12) := box23791_8_gram5_rightRows.map Grid.ofRows
private theorem box23791_8_gram5_right_eq : splitChild? row23791Orientation.signs box23791_8_gram5_run0 0 0 1 2 (70422247599544) true = box23791_8_gram5_right := by decide +kernel

private def box23791_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram5_left.bind (run row23791Orientation.signs 22 0x71b4b164b18271628132b681826164707460216076206410b287b18460528132876182613251502171206120))).map Grid.toRows)
private def box23791_8_gram6_run0 : Option (Grid 12) := box23791_8_gram6_run0Rows.map Grid.ofRows
private theorem box23791_8_gram6_run0_eq : (box23791_8_gram5_left.bind (run row23791Orientation.signs 22 0x71b4b164b18271628132b681826164707460216076206410b287b18460528132876182613251502171206120)) = box23791_8_gram6_run0 := by decide +kernel

private theorem box23791_8_gram6_run : box23791_8_gram5_left.bind (run row23791Orientation.signs 22 0x71b4b164b18271628132b681826164707460216076206410b287b18460528132876182613251502171206120) = box23791_8_gram6_run0 :=
  box23791_8_gram6_run0_eq

def box23791_8_gram6 : Tree 12 := .close 22 0x71b4b164b18271628132b681826164707460216076206410b287b18460528132876182613251502171206120
private theorem box23791_8_gram6_checked : box23791_8_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram6_run (by decide +kernel)

private def box23791_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram5_right.bind (run row23791Orientation.signs 32 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297a896a176a0767395a1827182976295627532743292319031a697a297a896918673959283a0729762956291628132768142818261806143514251923184705470916275328132803243818261806192318470746076206410a8b7a297918673959283986397536352615260528732753281328032826153215021732071203210))).map Grid.toRows)
private def box23791_8_gram7_run0 : Option (Grid 12) := box23791_8_gram7_run0Rows.map Grid.ofRows
private theorem box23791_8_gram7_run0_eq : (box23791_8_gram5_right.bind (run row23791Orientation.signs 32 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297a896a176a0767395a1827182976295627532743292319031a697a297a896918673959283a0729762956291628132768142818261806143514251923184705470916275328132803243818261806192318470746076206410a8b7a297918673959283986397536352615260528732753281328032826153215021732071203210)) = box23791_8_gram7_run0 := by decide +kernel

private def box23791_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram7_run0.bind (run row23791Orientation.signs 32 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297a896a176a0767395a1827182976295627532743292319031a697a297a896918673959283a0729762956291628132768142818261806143514251923184705470))).map Grid.toRows)
private def box23791_8_gram7_run32 : Option (Grid 12) := box23791_8_gram7_run32Rows.map Grid.ofRows
private theorem box23791_8_gram7_run32_eq : (box23791_8_gram7_run0.bind (run row23791Orientation.signs 32 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297a896a176a0767395a1827182976295627532743292319031a697a297a896918673959283a0729762956291628132768142818261806143514251923184705470)) = box23791_8_gram7_run32 := by decide +kernel

private def box23791_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram7_run32.bind (run row23791Orientation.signs 32 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297))).map Grid.toRows)
private def box23791_8_gram7_run64 : Option (Grid 12) := box23791_8_gram7_run64Rows.map Grid.ofRows
private theorem box23791_8_gram7_run64_eq : (box23791_8_gram7_run32.bind (run row23791Orientation.signs 32 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297)) = box23791_8_gram7_run64 := by decide +kernel

private def box23791_8_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram7_run64.bind (run row23791Orientation.signs 1 0x7096))).map Grid.toRows)
private def box23791_8_gram7_run96 : Option (Grid 12) := box23791_8_gram7_run96Rows.map Grid.ofRows
private theorem box23791_8_gram7_run96_eq : (box23791_8_gram7_run64.bind (run row23791Orientation.signs 1 0x7096)) = box23791_8_gram7_run96 := by decide +kernel

private theorem box23791_8_gram7_run : box23791_8_gram5_right.bind (run row23791Orientation.signs 97 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297a896a176a0767395a1827182976295627532743292319031a697a297a896918673959283a0729762956291628132768142818261806143514251923184705470916275328132803243818261806192318470746076206410a8b7a297918673959283986397536352615260528732753281328032826153215021732071203210) = box23791_8_gram7_run96 :=
  run_from_eq row23791Orientation.signs 32 65 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297a896a176a0767395a1827182976295627532743292319031a697a297a896918673959283a0729762956291628132768142818261806143514251923184705470916275328132803243818261806192318470746076206410a8b7a297918673959283986397536352615260528732753281328032826153215021732071203210 box23791_8_gram7_run0_eq (run_from_eq row23791Orientation.signs 32 33 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297a896a176a0767395a1827182976295627532743292319031a697a297a896918673959283a0729762956291628132768142818261806143514251923184705470 box23791_8_gram7_run32_eq (run_from_eq row23791Orientation.signs 32 1 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297 box23791_8_gram7_run64_eq (box23791_8_gram7_run96_eq)))

def box23791_8_gram7 : Tree 12 := .close 97 0x709697a5a573a532a391a541a24154319031432191a771a4a19342737453437191a7a37571a4a182a572753274328261426143514251a54164905470a86094a7a297a896a176a0767395a1827182976295627532743292319031a697a297a896918673959283a0729762956291628132768142818261806143514251923184705470916275328132803243818261806192318470746076206410a8b7a297918673959283986397536352615260528732753281328032826153215021732071203210
private theorem box23791_8_gram7_checked : box23791_8_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram7_run (by decide +kernel)

def box23791_8_gram5 : Tree 12 := .split 1 0x7620 1 2 (70422247599544) box23791_8_gram6 box23791_8_gram7
private theorem box23791_8_gram5_checked : box23791_8_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram5_run box23791_8_gram5_left_eq box23791_8_gram5_right_eq box23791_8_gram6_checked box23791_8_gram7_checked

private def box23791_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram4_right.bind (run row23791Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23791_8_gram8_run0 : Option (Grid 12) := box23791_8_gram8_run0Rows.map Grid.ofRows
private theorem box23791_8_gram8_run0_eq : (box23791_8_gram4_right.bind (run row23791Orientation.signs 1 0x7620)) = box23791_8_gram8_run0 := by decide +kernel

private theorem box23791_8_gram8_run : box23791_8_gram4_right.bind (run row23791Orientation.signs 1 0x7620) = box23791_8_gram8_run0 :=
  box23791_8_gram8_run0_eq

private def box23791_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram8_run0 0 0 1 2 (70422247599544) false).map Grid.toRows)
private def box23791_8_gram8_left : Option (Grid 12) := box23791_8_gram8_leftRows.map Grid.ofRows
private theorem box23791_8_gram8_left_eq : splitChild? row23791Orientation.signs box23791_8_gram8_run0 0 0 1 2 (70422247599544) false = box23791_8_gram8_left := by decide +kernel

private def box23791_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram8_run0 0 0 1 2 (70422247599544) true).map Grid.toRows)
private def box23791_8_gram8_right : Option (Grid 12) := box23791_8_gram8_rightRows.map Grid.ofRows
private theorem box23791_8_gram8_right_eq : splitChild? row23791Orientation.signs box23791_8_gram8_run0 0 0 1 2 (70422247599544) true = box23791_8_gram8_right := by decide +kernel

private def box23791_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram8_left.bind (run row23791Orientation.signs 32 0x42b3b273b24343b2b382b2814371b2717461826142617621642173214321649071602160762094a771b4b18490839863b1829762605284328132438142818471876182618061923150217460716021607620732064106310b28791869863635260528132876182613251632150212160712061204210))).map Grid.toRows)
private def box23791_8_gram9_run0 : Option (Grid 12) := box23791_8_gram9_run0Rows.map Grid.ofRows
private theorem box23791_8_gram9_run0_eq : (box23791_8_gram8_left.bind (run row23791Orientation.signs 32 0x42b3b273b24343b2b382b2814371b2717461826142617621642173214321649071602160762094a771b4b18490839863b1829762605284328132438142818471876182618061923150217460716021607620732064106310b28791869863635260528132876182613251632150212160712061204210)) = box23791_8_gram9_run0 := by decide +kernel

private def box23791_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram9_run0.bind (run row23791Orientation.signs 27 0x42b3b273b24343b2b382b2814371b2717461826142617621642173214321649071602160762094a771b4b18490839863b18297626052))).map Grid.toRows)
private def box23791_8_gram9_run32 : Option (Grid 12) := box23791_8_gram9_run32Rows.map Grid.ofRows
private theorem box23791_8_gram9_run32_eq : (box23791_8_gram9_run0.bind (run row23791Orientation.signs 27 0x42b3b273b24343b2b382b2814371b2717461826142617621642173214321649071602160762094a771b4b18490839863b18297626052)) = box23791_8_gram9_run32 := by decide +kernel

private theorem box23791_8_gram9_run : box23791_8_gram8_left.bind (run row23791Orientation.signs 59 0x42b3b273b24343b2b382b2814371b2717461826142617621642173214321649071602160762094a771b4b18490839863b1829762605284328132438142818471876182618061923150217460716021607620732064106310b28791869863635260528132876182613251632150212160712061204210) = box23791_8_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 27 0x42b3b273b24343b2b382b2814371b2717461826142617621642173214321649071602160762094a771b4b18490839863b1829762605284328132438142818471876182618061923150217460716021607620732064106310b28791869863635260528132876182613251632150212160712061204210 box23791_8_gram9_run0_eq (box23791_8_gram9_run32_eq)

def box23791_8_gram9 : Tree 12 := .close 59 0x42b3b273b24343b2b382b2814371b2717461826142617621642173214321649071602160762094a771b4b18490839863b1829762605284328132438142818471876182618061923150217460716021607620732064106310b28791869863635260528132876182613251632150212160712061204210
private theorem box23791_8_gram9_checked : box23791_8_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram9_run (by decide +kernel)

private def box23791_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram8_right.bind (run row23791Orientation.signs 27 0x81328261923191869283b38291628532813282619231813282616410b287918692839863635261526052813287215321502171203210))).map Grid.toRows)
private def box23791_8_gram10_run0 : Option (Grid 12) := box23791_8_gram10_run0Rows.map Grid.ofRows
private theorem box23791_8_gram10_run0_eq : (box23791_8_gram8_right.bind (run row23791Orientation.signs 27 0x81328261923191869283b38291628532813282619231813282616410b287918692839863635261526052813287215321502171203210)) = box23791_8_gram10_run0 := by decide +kernel

private theorem box23791_8_gram10_run : box23791_8_gram8_right.bind (run row23791Orientation.signs 27 0x81328261923191869283b38291628532813282619231813282616410b287918692839863635261526052813287215321502171203210) = box23791_8_gram10_run0 :=
  box23791_8_gram10_run0_eq

private def box23791_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram10_run0 0 0 0 7 (110740109250866) false).map Grid.toRows)
private def box23791_8_gram10_left : Option (Grid 12) := box23791_8_gram10_leftRows.map Grid.ofRows
private theorem box23791_8_gram10_left_eq : splitChild? row23791Orientation.signs box23791_8_gram10_run0 0 0 0 7 (110740109250866) false = box23791_8_gram10_left := by decide +kernel

private def box23791_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram10_run0 0 0 0 7 (110740109250866) true).map Grid.toRows)
private def box23791_8_gram10_right : Option (Grid 12) := box23791_8_gram10_rightRows.map Grid.ofRows
private theorem box23791_8_gram10_right_eq : splitChild? row23791Orientation.signs box23791_8_gram10_run0 0 0 0 7 (110740109250866) true = box23791_8_gram10_right := by decide +kernel

private def box23791_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram10_left.bind (run row23791Orientation.signs 32 0xb164b6816421427343214273425154314321b184427384324251543143214273437143214261438164716470a297b28797626481847187617460762073207120))).map Grid.toRows)
private def box23791_8_gram11_run0 : Option (Grid 12) := box23791_8_gram11_run0Rows.map Grid.ofRows
private theorem box23791_8_gram11_run0_eq : (box23791_8_gram10_left.bind (run row23791Orientation.signs 32 0xb164b6816421427343214273425154314321b184427384324251543143214273437143214261438164716470a297b28797626481847187617460762073207120)) = box23791_8_gram11_run0 := by decide +kernel

private theorem box23791_8_gram11_run : box23791_8_gram10_left.bind (run row23791Orientation.signs 32 0xb164b6816421427343214273425154314321b184427384324251543143214273437143214261438164716470a297b28797626481847187617460762073207120) = box23791_8_gram11_run0 :=
  box23791_8_gram11_run0_eq

private def box23791_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram11_run0 0 0 1 2 (77096188657467) false).map Grid.toRows)
private def box23791_8_gram11_left : Option (Grid 12) := box23791_8_gram11_leftRows.map Grid.ofRows
private theorem box23791_8_gram11_left_eq : splitChild? row23791Orientation.signs box23791_8_gram11_run0 0 0 1 2 (77096188657467) false = box23791_8_gram11_left := by decide +kernel

private def box23791_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram11_run0 0 0 1 2 (77096188657467) true).map Grid.toRows)
private def box23791_8_gram11_right : Option (Grid 12) := box23791_8_gram11_rightRows.map Grid.ofRows
private theorem box23791_8_gram11_right_eq : splitChild? row23791Orientation.signs box23791_8_gram11_run0 0 0 1 2 (77096188657467) true = box23791_8_gram11_right := by decide +kernel

private def box23791_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram11_left.bind (run row23791Orientation.signs 27 0xa693a372a391a671a24176217321a17671b4b1644273a692b18291626352615274328132b68164718261923176216421732071203210))).map Grid.toRows)
private def box23791_8_gram12_run0 : Option (Grid 12) := box23791_8_gram12_run0Rows.map Grid.ofRows
private theorem box23791_8_gram12_run0_eq : (box23791_8_gram11_left.bind (run row23791Orientation.signs 27 0xa693a372a391a671a24176217321a17671b4b1644273a692b18291626352615274328132b68164718261923176216421732071203210)) = box23791_8_gram12_run0 := by decide +kernel

private theorem box23791_8_gram12_run : box23791_8_gram11_left.bind (run row23791Orientation.signs 27 0xa693a372a391a671a24176217321a17671b4b1644273a692b18291626352615274328132b68164718261923176216421732071203210) = box23791_8_gram12_run0 :=
  box23791_8_gram12_run0_eq

def box23791_8_gram12 : Tree 12 := .close 27 0xa693a372a391a671a24176217321a17671b4b1644273a692b18291626352615274328132b68164718261923176216421732071203210
private theorem box23791_8_gram12_checked : box23791_8_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram12_run (by decide +kernel)

private def box23791_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram11_right.bind (run row23791Orientation.signs 14 0x81b4b1828432813282614321b2874273615287214321732071203210))).map Grid.toRows)
private def box23791_8_gram13_run0 : Option (Grid 12) := box23791_8_gram13_run0Rows.map Grid.ofRows
private theorem box23791_8_gram13_run0_eq : (box23791_8_gram11_right.bind (run row23791Orientation.signs 14 0x81b4b1828432813282614321b2874273615287214321732071203210)) = box23791_8_gram13_run0 := by decide +kernel

private theorem box23791_8_gram13_run : box23791_8_gram11_right.bind (run row23791Orientation.signs 14 0x81b4b1828432813282614321b2874273615287214321732071203210) = box23791_8_gram13_run0 :=
  box23791_8_gram13_run0_eq

def box23791_8_gram13 : Tree 12 := .close 14 0x81b4b1828432813282614321b2874273615287214321732071203210
private theorem box23791_8_gram13_checked : box23791_8_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram13_run (by decide +kernel)

def box23791_8_gram11 : Tree 12 := .split 32 0xb164b6816421427343214273425154314321b184427384324251543143214273437143214261438164716470a297b28797626481847187617460762073207120 1 2 (77096188657467) box23791_8_gram12 box23791_8_gram13
private theorem box23791_8_gram11_checked : box23791_8_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram11_run box23791_8_gram11_left_eq box23791_8_gram11_right_eq box23791_8_gram12_checked box23791_8_gram13_checked

private def box23791_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram10_right.bind (run row23791Orientation.signs 27 0x721071b4b184b18284b18471745171b4b184b273b382b18284325481847174514251b273873275325481847187617460762073207120))).map Grid.toRows)
private def box23791_8_gram14_run0 : Option (Grid 12) := box23791_8_gram14_run0Rows.map Grid.ofRows
private theorem box23791_8_gram14_run0_eq : (box23791_8_gram10_right.bind (run row23791Orientation.signs 27 0x721071b4b184b18284b18471745171b4b184b273b382b18284325481847174514251b273873275325481847187617460762073207120)) = box23791_8_gram14_run0 := by decide +kernel

private theorem box23791_8_gram14_run : box23791_8_gram10_right.bind (run row23791Orientation.signs 27 0x721071b4b184b18284b18471745171b4b184b273b382b18284325481847174514251b273873275325481847187617460762073207120) = box23791_8_gram14_run0 :=
  box23791_8_gram14_run0_eq

def box23791_8_gram14 : Tree 12 := .close 27 0x721071b4b184b18284b18471745171b4b184b273b382b18284325481847174514251b273873275325481847187617460762073207120
private theorem box23791_8_gram14_checked : box23791_8_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram14_run (by decide +kernel)

def box23791_8_gram10 : Tree 12 := .split 27 0x81328261923191869283b38291628532813282619231813282616410b287918692839863635261526052813287215321502171203210 0 7 (110740109250866) box23791_8_gram11 box23791_8_gram14
private theorem box23791_8_gram10_checked : box23791_8_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram10_run box23791_8_gram10_left_eq box23791_8_gram10_right_eq box23791_8_gram11_checked box23791_8_gram14_checked

def box23791_8_gram8 : Tree 12 := .split 1 0x7620 1 2 (70422247599544) box23791_8_gram9 box23791_8_gram10
private theorem box23791_8_gram8_checked : box23791_8_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram8_run box23791_8_gram8_left_eq box23791_8_gram8_right_eq box23791_8_gram9_checked box23791_8_gram10_checked

def box23791_8_gram4 : Tree 12 := .split 22 0x8132826132106152605281326481548182615021216032106152605281328261502121606052502161203210 0 7 (100032037733853) box23791_8_gram5 box23791_8_gram8
private theorem box23791_8_gram4_checked : box23791_8_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram4_run box23791_8_gram4_left_eq box23791_8_gram4_right_eq box23791_8_gram5_checked box23791_8_gram8_checked

private def box23791_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram3_right.bind (run row23791Orientation.signs 32 0x91867395b18492839863428185618261806142517182635261526052753284328132803264815481826142515321502191602130321097536152605285328132548182615021213032102130732032106152813221303210))).map Grid.toRows)
private def box23791_8_gram15_run0 : Option (Grid 12) := box23791_8_gram15_run0Rows.map Grid.ofRows
private theorem box23791_8_gram15_run0_eq : (box23791_8_gram3_right.bind (run row23791Orientation.signs 32 0x91867395b18492839863428185618261806142517182635261526052753284328132803264815481826142515321502191602130321097536152605285328132548182615021213032102130732032106152813221303210)) = box23791_8_gram15_run0 := by decide +kernel

private def box23791_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram15_run0.bind (run row23791Orientation.signs 12 0x91867395b184928398634281856182618061425171826352))).map Grid.toRows)
private def box23791_8_gram15_run32 : Option (Grid 12) := box23791_8_gram15_run32Rows.map Grid.ofRows
private theorem box23791_8_gram15_run32_eq : (box23791_8_gram15_run0.bind (run row23791Orientation.signs 12 0x91867395b184928398634281856182618061425171826352)) = box23791_8_gram15_run32 := by decide +kernel

private theorem box23791_8_gram15_run : box23791_8_gram3_right.bind (run row23791Orientation.signs 44 0x91867395b18492839863428185618261806142517182635261526052753284328132803264815481826142515321502191602130321097536152605285328132548182615021213032102130732032106152813221303210) = box23791_8_gram15_run32 :=
  run_from_eq row23791Orientation.signs 32 12 0x91867395b18492839863428185618261806142517182635261526052753284328132803264815481826142515321502191602130321097536152605285328132548182615021213032102130732032106152813221303210 box23791_8_gram15_run0_eq (box23791_8_gram15_run32_eq)

private def box23791_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram15_run32 0 0 0 7 (100032037733853) false).map Grid.toRows)
private def box23791_8_gram15_left : Option (Grid 12) := box23791_8_gram15_leftRows.map Grid.ofRows
private theorem box23791_8_gram15_left_eq : splitChild? row23791Orientation.signs box23791_8_gram15_run32 0 0 0 7 (100032037733853) false = box23791_8_gram15_left := by decide +kernel

private def box23791_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram15_run32 0 0 0 7 (100032037733853) true).map Grid.toRows)
private def box23791_8_gram15_right : Option (Grid 12) := box23791_8_gram15_rightRows.map Grid.ofRows
private theorem box23791_8_gram15_right_eq : splitChild? row23791Orientation.signs box23791_8_gram15_run32 0 0 0 7 (100032037733853) true = box23791_8_gram15_right := by decide +kernel

private def box23791_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram15_left.bind (run row23791Orientation.signs 17 0xa1827532a896a697a2979760a8b77432768143814281748084708720762073207120))).map Grid.toRows)
private def box23791_8_gram16_run0 : Option (Grid 12) := box23791_8_gram16_run0Rows.map Grid.ofRows
private theorem box23791_8_gram16_run0_eq : (box23791_8_gram15_left.bind (run row23791Orientation.signs 17 0xa1827532a896a697a2979760a8b77432768143814281748084708720762073207120)) = box23791_8_gram16_run0 := by decide +kernel

private theorem box23791_8_gram16_run : box23791_8_gram15_left.bind (run row23791Orientation.signs 17 0xa1827532a896a697a2979760a8b77432768143814281748084708720762073207120) = box23791_8_gram16_run0 :=
  box23791_8_gram16_run0_eq

private def box23791_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram16_run0 0 0 0 7 (89323966216840) false).map Grid.toRows)
private def box23791_8_gram16_left : Option (Grid 12) := box23791_8_gram16_leftRows.map Grid.ofRows
private theorem box23791_8_gram16_left_eq : splitChild? row23791Orientation.signs box23791_8_gram16_run0 0 0 0 7 (89323966216840) false = box23791_8_gram16_left := by decide +kernel

private def box23791_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram16_run0 0 0 0 7 (89323966216840) true).map Grid.toRows)
private def box23791_8_gram16_right : Option (Grid 12) := box23791_8_gram16_rightRows.map Grid.ofRows
private theorem box23791_8_gram16_right_eq : splitChild? row23791Orientation.signs box23791_8_gram16_run0 0 0 0 7 (89323966216840) true = box23791_8_gram16_right := by decide +kernel

private def box23791_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram16_left.bind (run row23791Orientation.signs 18 0x73a5a573a5627562a391a541731071a991a7a697a297a197a17676905470976076207120))).map Grid.toRows)
private def box23791_8_gram17_run0 : Option (Grid 12) := box23791_8_gram17_run0Rows.map Grid.ofRows
private theorem box23791_8_gram17_run0_eq : (box23791_8_gram16_left.bind (run row23791Orientation.signs 18 0x73a5a573a5627562a391a541731071a991a7a697a297a197a17676905470976076207120)) = box23791_8_gram17_run0 := by decide +kernel

private theorem box23791_8_gram17_run : box23791_8_gram16_left.bind (run row23791Orientation.signs 18 0x73a5a573a5627562a391a541731071a991a7a697a297a197a17676905470976076207120) = box23791_8_gram17_run0 :=
  box23791_8_gram17_run0_eq

def box23791_8_gram17 : Tree 12 := .close 18 0x73a5a573a5627562a391a541731071a991a7a697a297a197a17676905470976076207120
private theorem box23791_8_gram17_checked : box23791_8_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram17_run (by decide +kernel)

private def box23791_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram16_right.bind (run row23791Orientation.signs 32 0x81a7a875a593a562a8328732a861a6907310a07671a4a893a6937451a0315470a176a37571a4a69374514051a5415470a176a37571a474514051a5415470a17671a4a6937532a1767395a37574514051a5415470a697a176a182a57275329760a697a2977395768140515470976076207120))).map Grid.toRows)
private def box23791_8_gram18_run0 : Option (Grid 12) := box23791_8_gram18_run0Rows.map Grid.ofRows
private theorem box23791_8_gram18_run0_eq : (box23791_8_gram16_right.bind (run row23791Orientation.signs 32 0x81a7a875a593a562a8328732a861a6907310a07671a4a893a6937451a0315470a176a37571a4a69374514051a5415470a176a37571a474514051a5415470a17671a4a6937532a1767395a37574514051a5415470a697a176a182a57275329760a697a2977395768140515470976076207120)) = box23791_8_gram18_run0 := by decide +kernel

private def box23791_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram18_run0.bind (run row23791Orientation.signs 25 0x81a7a875a593a562a8328732a861a6907310a07671a4a893a6937451a0315470a176a37571a4a69374514051a5415470a176))).map Grid.toRows)
private def box23791_8_gram18_run32 : Option (Grid 12) := box23791_8_gram18_run32Rows.map Grid.ofRows
private theorem box23791_8_gram18_run32_eq : (box23791_8_gram18_run0.bind (run row23791Orientation.signs 25 0x81a7a875a593a562a8328732a861a6907310a07671a4a893a6937451a0315470a176a37571a4a69374514051a5415470a176)) = box23791_8_gram18_run32 := by decide +kernel

private theorem box23791_8_gram18_run : box23791_8_gram16_right.bind (run row23791Orientation.signs 57 0x81a7a875a593a562a8328732a861a6907310a07671a4a893a6937451a0315470a176a37571a4a69374514051a5415470a176a37571a474514051a5415470a17671a4a6937532a1767395a37574514051a5415470a697a176a182a57275329760a697a2977395768140515470976076207120) = box23791_8_gram18_run32 :=
  run_from_eq row23791Orientation.signs 32 25 0x81a7a875a593a562a8328732a861a6907310a07671a4a893a6937451a0315470a176a37571a4a69374514051a5415470a176a37571a474514051a5415470a17671a4a6937532a1767395a37574514051a5415470a697a176a182a57275329760a697a2977395768140515470976076207120 box23791_8_gram18_run0_eq (box23791_8_gram18_run32_eq)

def box23791_8_gram18 : Tree 12 := .close 57 0x81a7a875a593a562a8328732a861a6907310a07671a4a893a6937451a0315470a176a37571a4a69374514051a5415470a176a37571a474514051a5415470a17671a4a6937532a1767395a37574514051a5415470a697a176a182a57275329760a697a2977395768140515470976076207120
private theorem box23791_8_gram18_checked : box23791_8_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram18_run (by decide +kernel)

def box23791_8_gram16 : Tree 12 := .split 17 0xa1827532a896a697a2979760a8b77432768143814281748084708720762073207120 0 7 (89323966216840) box23791_8_gram17 box23791_8_gram18
private theorem box23791_8_gram16_checked : box23791_8_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram16_run box23791_8_gram16_left_eq box23791_8_gram16_right_eq box23791_8_gram17_checked box23791_8_gram18_checked

private def box23791_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram15_right.bind (run row23791Orientation.signs 1 0x6421))).map Grid.toRows)
private def box23791_8_gram19_run0 : Option (Grid 12) := box23791_8_gram19_run0Rows.map Grid.ofRows
private theorem box23791_8_gram19_run0_eq : (box23791_8_gram15_right.bind (run row23791Orientation.signs 1 0x6421)) = box23791_8_gram19_run0 := by decide +kernel

private theorem box23791_8_gram19_run : box23791_8_gram15_right.bind (run row23791Orientation.signs 1 0x6421) = box23791_8_gram19_run0 :=
  box23791_8_gram19_run0_eq

private def box23791_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram19_run0 0 0 0 7 (110740109250866) false).map Grid.toRows)
private def box23791_8_gram19_left : Option (Grid 12) := box23791_8_gram19_leftRows.map Grid.ofRows
private theorem box23791_8_gram19_left_eq : splitChild? row23791Orientation.signs box23791_8_gram19_run0 0 0 0 7 (110740109250866) false = box23791_8_gram19_left := by decide +kernel

private def box23791_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram19_run0 0 0 0 7 (110740109250866) true).map Grid.toRows)
private def box23791_8_gram19_right : Option (Grid 12) := box23791_8_gram19_rightRows.map Grid.ofRows
private theorem box23791_8_gram19_right_eq : splitChild? row23791Orientation.signs box23791_8_gram19_run0 0 0 0 7 (110740109250866) true = box23791_8_gram19_right := by decide +kernel

private def box23791_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram19_left.bind (run row23791Orientation.signs 6 0x438154707532746076207320))).map Grid.toRows)
private def box23791_8_gram20_run0 : Option (Grid 12) := box23791_8_gram20_run0Rows.map Grid.ofRows
private theorem box23791_8_gram20_run0_eq : (box23791_8_gram19_left.bind (run row23791Orientation.signs 6 0x438154707532746076207320)) = box23791_8_gram20_run0 := by decide +kernel

private theorem box23791_8_gram20_run : box23791_8_gram19_left.bind (run row23791Orientation.signs 6 0x438154707532746076207320) = box23791_8_gram20_run0 :=
  box23791_8_gram20_run0_eq

private def box23791_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram20_run0 0 0 1 2 (93254990809796) false).map Grid.toRows)
private def box23791_8_gram20_left : Option (Grid 12) := box23791_8_gram20_leftRows.map Grid.ofRows
private theorem box23791_8_gram20_left_eq : splitChild? row23791Orientation.signs box23791_8_gram20_run0 0 0 1 2 (93254990809796) false = box23791_8_gram20_left := by decide +kernel

private def box23791_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram20_run0 0 0 1 2 (93254990809796) true).map Grid.toRows)
private def box23791_8_gram20_right : Option (Grid 12) := box23791_8_gram20_rightRows.map Grid.ofRows
private theorem box23791_8_gram20_right_eq : splitChild? row23791Orientation.signs box23791_8_gram20_run0 0 0 1 2 (93254990809796) true = box23791_8_gram20_right := by decide +kernel

private def box23791_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram20_left.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a697a197a176a076a692a0729762916292317620a297918692839083986397539162635261526052a071923153215021732071203210))).map Grid.toRows)
private def box23791_8_gram21_run0 : Option (Grid 12) := box23791_8_gram21_run0Rows.map Grid.ofRows
private theorem box23791_8_gram21_run0_eq : (box23791_8_gram20_left.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a697a197a176a076a692a0729762916292317620a297918692839083986397539162635261526052a071923153215021732071203210)) = box23791_8_gram21_run0 := by decide +kernel

private theorem box23791_8_gram21_run : box23791_8_gram20_left.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a697a197a176a076a692a0729762916292317620a297918692839083986397539162635261526052a071923153215021732071203210) = box23791_8_gram21_run0 :=
  box23791_8_gram21_run0_eq

def box23791_8_gram21 : Tree 12 := .close 32 0xa6717621a69071a991a7a697a197a176a076a692a0729762916292317620a297918692839083986397539162635261526052a071923153215021732071203210
private theorem box23791_8_gram21_checked : box23791_8_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram21_run (by decide +kernel)

private def box23791_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram20_right.bind (run row23791Orientation.signs 32 0x709697a49083986394539762956263527432543243714261806142519231732153214321649054909160213076207120321094a791869283908398639753635261526052428184717451425187217321532180215021213071203210))).map Grid.toRows)
private def box23791_8_gram22_run0 : Option (Grid 12) := box23791_8_gram22_run0Rows.map Grid.ofRows
private theorem box23791_8_gram22_run0_eq : (box23791_8_gram20_right.bind (run row23791Orientation.signs 32 0x709697a49083986394539762956263527432543243714261806142519231732153214321649054909160213076207120321094a791869283908398639753635261526052428184717451425187217321532180215021213071203210)) = box23791_8_gram22_run0 := by decide +kernel

private def box23791_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram22_run0.bind (run row23791Orientation.signs 14 0x709697a4908398639453976295626352743254324371426180614251))).map Grid.toRows)
private def box23791_8_gram22_run32 : Option (Grid 12) := box23791_8_gram22_run32Rows.map Grid.ofRows
private theorem box23791_8_gram22_run32_eq : (box23791_8_gram22_run0.bind (run row23791Orientation.signs 14 0x709697a4908398639453976295626352743254324371426180614251)) = box23791_8_gram22_run32 := by decide +kernel

private theorem box23791_8_gram22_run : box23791_8_gram20_right.bind (run row23791Orientation.signs 46 0x709697a49083986394539762956263527432543243714261806142519231732153214321649054909160213076207120321094a791869283908398639753635261526052428184717451425187217321532180215021213071203210) = box23791_8_gram22_run32 :=
  run_from_eq row23791Orientation.signs 32 14 0x709697a49083986394539762956263527432543243714261806142519231732153214321649054909160213076207120321094a791869283908398639753635261526052428184717451425187217321532180215021213071203210 box23791_8_gram22_run0_eq (box23791_8_gram22_run32_eq)

def box23791_8_gram22 : Tree 12 := .close 46 0x709697a49083986394539762956263527432543243714261806142519231732153214321649054909160213076207120321094a791869283908398639753635261526052428184717451425187217321532180215021213071203210
private theorem box23791_8_gram22_checked : box23791_8_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram22_run (by decide +kernel)

def box23791_8_gram20 : Tree 12 := .split 6 0x438154707532746076207320 1 2 (93254990809796) box23791_8_gram21 box23791_8_gram22
private theorem box23791_8_gram20_checked : box23791_8_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram20_run box23791_8_gram20_left_eq box23791_8_gram20_right_eq box23791_8_gram21_checked box23791_8_gram22_checked

private def box23791_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram19_right.bind (run row23791Orientation.signs 32 0x217071b4b18484b2b182748142818471748071b4b184b27384b2b382b18284b1b184b273b382b18284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b3827410b2878732872173207120))).map Grid.toRows)
private def box23791_8_gram23_run0 : Option (Grid 12) := box23791_8_gram23_run0Rows.map Grid.ofRows
private theorem box23791_8_gram23_run0_eq : (box23791_8_gram19_right.bind (run row23791Orientation.signs 32 0x217071b4b18484b2b182748142818471748071b4b184b27384b2b382b18284b1b184b273b382b18284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b3827410b2878732872173207120)) = box23791_8_gram23_run0 := by decide +kernel

private def box23791_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram23_run0.bind (run row23791Orientation.signs 10 0x217071b4b18484b2b182748142818471748071b4))).map Grid.toRows)
private def box23791_8_gram23_run32 : Option (Grid 12) := box23791_8_gram23_run32Rows.map Grid.ofRows
private theorem box23791_8_gram23_run32_eq : (box23791_8_gram23_run0.bind (run row23791Orientation.signs 10 0x217071b4b18484b2b182748142818471748071b4)) = box23791_8_gram23_run32 := by decide +kernel

private theorem box23791_8_gram23_run : box23791_8_gram19_right.bind (run row23791Orientation.signs 42 0x217071b4b18484b2b182748142818471748071b4b184b27384b2b382b18284b1b184b273b382b18284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b3827410b2878732872173207120) = box23791_8_gram23_run32 :=
  run_from_eq row23791Orientation.signs 32 10 0x217071b4b18484b2b182748142818471748071b4b184b27384b2b382b18284b1b184b273b382b18284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b3827410b2878732872173207120 box23791_8_gram23_run0_eq (box23791_8_gram23_run32_eq)

def box23791_8_gram23 : Tree 12 := .close 42 0x217071b4b18484b2b182748142818471748071b4b184b27384b2b382b18284b1b184b273b382b18284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b3827410b2878732872173207120
private theorem box23791_8_gram23_checked : box23791_8_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram23_run (by decide +kernel)

def box23791_8_gram19 : Tree 12 := .split 1 0x6421 0 7 (110740109250866) box23791_8_gram20 box23791_8_gram23
private theorem box23791_8_gram19_checked : box23791_8_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram19_run box23791_8_gram19_left_eq box23791_8_gram19_right_eq box23791_8_gram20_checked box23791_8_gram23_checked

def box23791_8_gram15 : Tree 12 := .split 44 0x91867395b18492839863428185618261806142517182635261526052753284328132803264815481826142515321502191602130321097536152605285328132548182615021213032102130732032106152813221303210 0 7 (100032037733853) box23791_8_gram16 box23791_8_gram19
private theorem box23791_8_gram15_checked : box23791_8_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram15_run box23791_8_gram15_left_eq box23791_8_gram15_right_eq box23791_8_gram16_checked box23791_8_gram19_checked

def box23791_8_gram3 : Tree 12 := .split 0 0x0 1 2 (83770129715390) box23791_8_gram4 box23791_8_gram15
private theorem box23791_8_gram3_checked : box23791_8_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram3_run box23791_8_gram3_left_eq box23791_8_gram3_right_eq box23791_8_gram4_checked box23791_8_gram15_checked

def box23791_8_gram1 : Tree 12 := .split 8 0x80328061213032107082615221303210 0 7 (78615894699827) box23791_8_gram2 box23791_8_gram3
theorem box23791_8_gram1_checked : box23791_8_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram1_run box23791_8_gram1_left_eq box23791_8_gram1_right_eq box23791_8_gram2_checked box23791_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
