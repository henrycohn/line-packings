module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11980_3_start : Option (Grid 12) := box11980_3_startRows.map Grid.ofRows
private theorem box11980_3_start_eq : (some (angleStart row11980Pattern row11980Cuts (204896190859312, 205265626766245))) = box11980_3_start := by decide +kernel

private def box11980_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_start.bind (run row11980Orientation.signs 28 0x92b6763292716130213096b7b376b2763276b372763260323276b263b37276323276b263b372763232769275b263b3726172763265803270))).map Grid.toRows)
private def box11980_3_gram0_run0 : Option (Grid 12) := box11980_3_gram0_run0Rows.map Grid.ofRows
private theorem box11980_3_gram0_run0_eq : (box11980_3_start.bind (run row11980Orientation.signs 28 0x92b6763292716130213096b7b376b2763276b372763260323276b263b37276323276b263b372763232769275b263b3726172763265803270)) = box11980_3_gram0_run0 := by decide +kernel

private theorem box11980_3_gram0_run : box11980_3_start.bind (run row11980Orientation.signs 28 0x92b6763292716130213096b7b376b2763276b372763260323276b263b37276323276b263b372763232769275b263b3726172763265803270) = box11980_3_gram0_run0 :=
  box11980_3_gram0_run0_eq

private def box11980_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_3_gram0_run0 0 0 5 11 (-111046945961444) false).map Grid.toRows)
private def box11980_3_gram0_left : Option (Grid 12) := box11980_3_gram0_leftRows.map Grid.ofRows
private theorem box11980_3_gram0_left_eq : splitChild? row11980Orientation.signs box11980_3_gram0_run0 0 0 5 11 (-111046945961444) false = box11980_3_gram0_left := by decide +kernel

private def box11980_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_3_gram0_run0 0 0 5 11 (-111046945961444) true).map Grid.toRows)
private def box11980_3_gram0_right : Option (Grid 12) := box11980_3_gram0_rightRows.map Grid.ofRows
private theorem box11980_3_gram0_right_eq : splitChild? row11980Orientation.signs box11980_3_gram0_run0 0 0 5 11 (-111046945961444) true = box11980_3_gram0_right := by decide +kernel

private def box11980_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram0_left.bind (run row11980Orientation.signs 32 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054518381636153b59291725062603250414031a721652121304310321051ba53b861a7219792b6a286a976a7b582b5b295b8754365b1a451a4a19451738753b592b172917276324031a7212130321054ba53b853b7b197219792b6b295b8754365a1948753b592917254ba65b964b953b853b792b6a97696b592b5b8a5b495b295))).map Grid.toRows)
private def box11980_3_gram1_run0 : Option (Grid 12) := box11980_3_gram1_run0Rows.map Grid.ofRows
private theorem box11980_3_gram1_run0_eq : (box11980_3_gram0_left.bind (run row11980Orientation.signs 32 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054518381636153b59291725062603250414031a721652121304310321051ba53b861a7219792b6a286a976a7b582b5b295b8754365b1a451a4a19451738753b592b172917276324031a7212130321054ba53b853b7b197219792b6b295b8754365a1948753b592917254ba65b964b953b853b792b6a97696b592b5b8a5b495b295)) = box11980_3_gram1_run0 := by decide +kernel

private def box11980_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram1_run0.bind (run row11980Orientation.signs 32 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054518381636153b59291725062603250414031a721652121304310321051ba53b861a7219792b6a286a976a7b582b5b295b8754365b1a451a4a19451738753b592))).map Grid.toRows)
private def box11980_3_gram1_run32 : Option (Grid 12) := box11980_3_gram1_run32Rows.map Grid.ofRows
private theorem box11980_3_gram1_run32_eq : (box11980_3_gram1_run0.bind (run row11980Orientation.signs 32 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054518381636153b59291725062603250414031a721652121304310321051ba53b861a7219792b6a286a976a7b582b5b295b8754365b1a451a4a19451738753b592)) = box11980_3_gram1_run32 := by decide +kernel

private def box11980_3_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram1_run32.bind (run row11980Orientation.signs 16 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054))).map Grid.toRows)
private def box11980_3_gram1_run64 : Option (Grid 12) := box11980_3_gram1_run64Rows.map Grid.ofRows
private theorem box11980_3_gram1_run64_eq : (box11980_3_gram1_run32.bind (run row11980Orientation.signs 16 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054)) = box11980_3_gram1_run64 := by decide +kernel

private theorem box11980_3_gram1_run : box11980_3_gram0_left.bind (run row11980Orientation.signs 80 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054518381636153b59291725062603250414031a721652121304310321051ba53b861a7219792b6a286a976a7b582b5b295b8754365b1a451a4a19451738753b592b172917276324031a7212130321054ba53b853b7b197219792b6b295b8754365a1948753b592917254ba65b964b953b853b792b6a97696b592b5b8a5b495b295) = box11980_3_gram1_run64 :=
  run_from_eq row11980Orientation.signs 32 48 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054518381636153b59291725062603250414031a721652121304310321051ba53b861a7219792b6a286a976a7b582b5b295b8754365b1a451a4a19451738753b592b172917276324031a7212130321054ba53b853b7b197219792b6b295b8754365a1948753b592917254ba65b964b953b853b792b6a97696b592b5b8a5b495b295 box11980_3_gram1_run0_eq (run_from_eq row11980Orientation.signs 32 16 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054518381636153b59291725062603250414031a721652121304310321051ba53b861a7219792b6a286a976a7b582b5b295b8754365b1a451a4a19451738753b592 box11980_3_gram1_run32_eq (box11980_3_gram1_run64_eq))

def box11980_3_gram1 : Tree 12 := .close 80 0x54606540541051ba64b9a1b7a7b596b5b1a57195b175a1754065a19451946054518381636153b59291725062603250414031a721652121304310321051ba53b861a7219792b6a286a976a7b582b5b295b8754365b1a451a4a19451738753b592b172917276324031a7212130321054ba53b853b7b197219792b6b295b8754365a1948753b592917254ba65b964b953b853b792b6a97696b592b5b8a5b495b295
private theorem box11980_3_gram1_checked : box11980_3_gram1.checkToFrom row11980Orientation.signs (fun _ => false) box11980_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box11980_3_gram1_run (by decide +kernel)

private def box11980_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram0_right.bind (run row11980Orientation.signs 2 0xa975a7b5))).map Grid.toRows)
private def box11980_3_gram2_run0 : Option (Grid 12) := box11980_3_gram2_run0Rows.map Grid.ofRows
private theorem box11980_3_gram2_run0_eq : (box11980_3_gram0_right.bind (run row11980Orientation.signs 2 0xa975a7b5)) = box11980_3_gram2_run0 := by decide +kernel

private theorem box11980_3_gram2_run : box11980_3_gram0_right.bind (run row11980Orientation.signs 2 0xa975a7b5) = box11980_3_gram2_run0 :=
  box11980_3_gram2_run0_eq

private def box11980_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_3_gram2_run0 0 0 8 11 (-111046945961444) false).map Grid.toRows)
private def box11980_3_gram2_left : Option (Grid 12) := box11980_3_gram2_leftRows.map Grid.ofRows
private theorem box11980_3_gram2_left_eq : splitChild? row11980Orientation.signs box11980_3_gram2_run0 0 0 8 11 (-111046945961444) false = box11980_3_gram2_left := by decide +kernel

private def box11980_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_3_gram2_run0 0 0 8 11 (-111046945961444) true).map Grid.toRows)
private def box11980_3_gram2_right : Option (Grid 12) := box11980_3_gram2_rightRows.map Grid.ofRows
private theorem box11980_3_gram2_right_eq : splitChild? row11980Orientation.signs box11980_3_gram2_run0 0 0 8 11 (-111046945961444) true = box11980_3_gram2_right := by decide +kernel

private def box11980_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram2_left.bind (run row11980Orientation.signs 18 0xb892b862927121303210219782b6b2869286b8a382b9a3b8a3b792b682b6b386b28682b5))).map Grid.toRows)
private def box11980_3_gram3_run0 : Option (Grid 12) := box11980_3_gram3_run0Rows.map Grid.ofRows
private theorem box11980_3_gram3_run0_eq : (box11980_3_gram2_left.bind (run row11980Orientation.signs 18 0xb892b862927121303210219782b6b2869286b8a382b9a3b8a3b792b682b6b386b28682b5)) = box11980_3_gram3_run0 := by decide +kernel

private theorem box11980_3_gram3_run : box11980_3_gram2_left.bind (run row11980Orientation.signs 18 0xb892b862927121303210219782b6b2869286b8a382b9a3b8a3b792b682b6b386b28682b5) = box11980_3_gram3_run0 :=
  box11980_3_gram3_run0_eq

def box11980_3_gram3 : Tree 12 := .close 18 0xb892b862927121303210219782b6b2869286b8a382b9a3b8a3b792b682b6b386b28682b5
private theorem box11980_3_gram3_checked : box11980_3_gram3.checkToFrom row11980Orientation.signs (fun _ => false) box11980_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11980_3_gram3_run (by decide +kernel)

private def box11980_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram2_right.bind (run row11980Orientation.signs 8 0x8163a27161a7b197a194917292b696b8))).map Grid.toRows)
private def box11980_3_gram4_run0 : Option (Grid 12) := box11980_3_gram4_run0Rows.map Grid.ofRows
private theorem box11980_3_gram4_run0_eq : (box11980_3_gram2_right.bind (run row11980Orientation.signs 8 0x8163a27161a7b197a194917292b696b8)) = box11980_3_gram4_run0 := by decide +kernel

private theorem box11980_3_gram4_run : box11980_3_gram2_right.bind (run row11980Orientation.signs 8 0x8163a27161a7b197a194917292b696b8) = box11980_3_gram4_run0 :=
  box11980_3_gram4_run0_eq

private def box11980_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_3_gram4_run0 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box11980_3_gram4_left : Option (Grid 12) := box11980_3_gram4_leftRows.map Grid.ofRows
private theorem box11980_3_gram4_left_eq : splitChild? row11980Orientation.signs box11980_3_gram4_run0 0 0 5 11 (-63937605559043) false = box11980_3_gram4_left := by decide +kernel

private def box11980_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_3_gram4_run0 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box11980_3_gram4_right : Option (Grid 12) := box11980_3_gram4_rightRows.map Grid.ofRows
private theorem box11980_3_gram4_right_eq : splitChild? row11980Orientation.signs box11980_3_gram4_run0 0 0 5 11 (-63937605559043) true = box11980_3_gram4_right := by decide +kernel

private def box11980_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram4_left.bind (run row11980Orientation.signs 32 0x91a4a163917263a1a671a361213061a86198a3b761a792b681a6b376a376b27632769172763276a12130619881a63276a1949172763276a12130619861a792b681a63276b2a5a194917276a1a271619861a7219792b681a6b2a5a975a19491726172a271219792b6a7b5b2a5))).map Grid.toRows)
private def box11980_3_gram5_run0 : Option (Grid 12) := box11980_3_gram5_run0Rows.map Grid.ofRows
private theorem box11980_3_gram5_run0_eq : (box11980_3_gram4_left.bind (run row11980Orientation.signs 32 0x91a4a163917263a1a671a361213061a86198a3b761a792b681a6b376a376b27632769172763276a12130619881a63276a1949172763276a12130619861a792b681a63276b2a5a194917276a1a271619861a7219792b681a6b2a5a975a19491726172a271219792b6a7b5b2a5)) = box11980_3_gram5_run0 := by decide +kernel

private def box11980_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram5_run0.bind (run row11980Orientation.signs 22 0x91a4a163917263a1a671a361213061a86198a3b761a792b681a6b376a376b27632769172763276a121306198))).map Grid.toRows)
private def box11980_3_gram5_run32 : Option (Grid 12) := box11980_3_gram5_run32Rows.map Grid.ofRows
private theorem box11980_3_gram5_run32_eq : (box11980_3_gram5_run0.bind (run row11980Orientation.signs 22 0x91a4a163917263a1a671a361213061a86198a3b761a792b681a6b376a376b27632769172763276a121306198)) = box11980_3_gram5_run32 := by decide +kernel

private theorem box11980_3_gram5_run : box11980_3_gram4_left.bind (run row11980Orientation.signs 54 0x91a4a163917263a1a671a361213061a86198a3b761a792b681a6b376a376b27632769172763276a12130619881a63276a1949172763276a12130619861a792b681a63276b2a5a194917276a1a271619861a7219792b681a6b2a5a975a19491726172a271219792b6a7b5b2a5) = box11980_3_gram5_run32 :=
  run_from_eq row11980Orientation.signs 32 22 0x91a4a163917263a1a671a361213061a86198a3b761a792b681a6b376a376b27632769172763276a12130619881a63276a1949172763276a12130619861a792b681a63276b2a5a194917276a1a271619861a7219792b681a6b2a5a975a19491726172a271219792b6a7b5b2a5 box11980_3_gram5_run0_eq (box11980_3_gram5_run32_eq)

def box11980_3_gram5 : Tree 12 := .close 54 0x91a4a163917263a1a671a361213061a86198a3b761a792b681a6b376a376b27632769172763276a12130619881a63276a1949172763276a12130619861a792b681a63276b2a5a194917276a1a271619861a7219792b681a6b2a5a975a19491726172a271219792b6a7b5b2a5
private theorem box11980_3_gram5_checked : box11980_3_gram5.checkToFrom row11980Orientation.signs (fun _ => false) box11980_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11980_3_gram5_run (by decide +kernel)

private def box11980_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_3_gram4_right.bind (run row11980Orientation.signs 15 0xb1a7b1a4a194a183a3616198a3b781a6a9b5a7b5b495a975b5a761a7a7b5))).map Grid.toRows)
private def box11980_3_gram6_run0 : Option (Grid 12) := box11980_3_gram6_run0Rows.map Grid.ofRows
private theorem box11980_3_gram6_run0_eq : (box11980_3_gram4_right.bind (run row11980Orientation.signs 15 0xb1a7b1a4a194a183a3616198a3b781a6a9b5a7b5b495a975b5a761a7a7b5)) = box11980_3_gram6_run0 := by decide +kernel

private theorem box11980_3_gram6_run : box11980_3_gram4_right.bind (run row11980Orientation.signs 15 0xb1a7b1a4a194a183a3616198a3b781a6a9b5a7b5b495a975b5a761a7a7b5) = box11980_3_gram6_run0 :=
  box11980_3_gram6_run0_eq

def box11980_3_gram6 : Tree 12 := .close 15 0xb1a7b1a4a194a183a3616198a3b781a6a9b5a7b5b495a975b5a761a7a7b5
private theorem box11980_3_gram6_checked : box11980_3_gram6.checkToFrom row11980Orientation.signs (fun _ => false) box11980_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11980_3_gram6_run (by decide +kernel)

def box11980_3_gram4 : Tree 12 := .split 8 0x8163a27161a7b197a194917292b696b8 5 11 (-63937605559043) box11980_3_gram5 box11980_3_gram6
private theorem box11980_3_gram4_checked : box11980_3_gram4.checkToFrom row11980Orientation.signs (fun _ => false) box11980_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11980_3_gram4_run box11980_3_gram4_left_eq box11980_3_gram4_right_eq box11980_3_gram5_checked box11980_3_gram6_checked

def box11980_3_gram2 : Tree 12 := .split 2 0xa975a7b5 8 11 (-111046945961444) box11980_3_gram3 box11980_3_gram4
private theorem box11980_3_gram2_checked : box11980_3_gram2.checkToFrom row11980Orientation.signs (fun _ => false) box11980_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11980_3_gram2_run box11980_3_gram2_left_eq box11980_3_gram2_right_eq box11980_3_gram3_checked box11980_3_gram4_checked

def box11980_3_gram0 : Tree 12 := .split 28 0x92b6763292716130213096b7b376b2763276b372763260323276b263b37276323276b263b372763232769275b263b3726172763265803270 5 11 (-111046945961444) box11980_3_gram1 box11980_3_gram2
private theorem box11980_3_gram0_checked : box11980_3_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_3_start = true :=
  Tree.checkToFrom_split_eq box11980_3_gram0_run box11980_3_gram0_left_eq box11980_3_gram0_right_eq box11980_3_gram1_checked box11980_3_gram2_checked

def box11980_3 : CoherenceTree 12 := .box box11980_3_gram0

theorem box11980_3_checked : box11980_3.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11980_3_gram0)
    box11980_3_start_eq box11980_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
