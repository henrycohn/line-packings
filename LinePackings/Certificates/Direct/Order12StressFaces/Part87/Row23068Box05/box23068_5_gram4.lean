module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.Bounds

/-! # Gram checks for row 23068 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051))).map Grid.toRows)
private def box23068_5_gram4_run0 : Option (Grid 12) := box23068_5_gram4_run0Rows.map Grid.ofRows
private theorem box23068_5_gram4_run0_eq : (box23068_5_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051)) = box23068_5_gram4_run0 := by decide +kernel

private theorem box23068_5_gram4_run : box23068_5_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051) = box23068_5_gram4_run0 :=
  box23068_5_gram4_run0_eq

private def box23068_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram4_run0 0 0 0 5 (184471778013021) false).map Grid.toRows)
private def box23068_5_gram4_left : Option (Grid 12) := box23068_5_gram4_leftRows.map Grid.ofRows
private theorem box23068_5_gram4_left_eq : splitChild? row23068Orientation.signs box23068_5_gram4_run0 0 0 0 5 (184471778013021) false = box23068_5_gram4_left := by decide +kernel

private def box23068_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram4_run0 0 0 0 5 (184471778013021) true).map Grid.toRows)
private def box23068_5_gram4_right : Option (Grid 12) := box23068_5_gram4_rightRows.map Grid.ofRows
private theorem box23068_5_gram4_right_eq : splitChild? row23068Orientation.signs box23068_5_gram4_run0 0 0 0 5 (184471778013021) true = box23068_5_gram4_right := by decide +kernel

private def box23068_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram4_left.bind (run row23068Orientation.signs 29 0x719421536152703291b065707460764021303210215370322130321070947460764021303210713270324390213032104251b051405121505310))).map Grid.toRows)
private def box23068_5_gram5_run0 : Option (Grid 12) := box23068_5_gram5_run0Rows.map Grid.ofRows
private theorem box23068_5_gram5_run0_eq : (box23068_5_gram4_left.bind (run row23068Orientation.signs 29 0x719421536152703291b065707460764021303210215370322130321070947460764021303210713270324390213032104251b051405121505310)) = box23068_5_gram5_run0 := by decide +kernel

private theorem box23068_5_gram5_run : box23068_5_gram4_left.bind (run row23068Orientation.signs 29 0x719421536152703291b065707460764021303210215370322130321070947460764021303210713270324390213032104251b051405121505310) = box23068_5_gram5_run0 :=
  box23068_5_gram5_run0_eq

private def box23068_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram5_run0 0 0 1 11 (34399307131785) false).map Grid.toRows)
private def box23068_5_gram5_left : Option (Grid 12) := box23068_5_gram5_leftRows.map Grid.ofRows
private theorem box23068_5_gram5_left_eq : splitChild? row23068Orientation.signs box23068_5_gram5_run0 0 0 1 11 (34399307131785) false = box23068_5_gram5_left := by decide +kernel

private def box23068_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram5_run0 0 0 1 11 (34399307131785) true).map Grid.toRows)
private def box23068_5_gram5_right : Option (Grid 12) := box23068_5_gram5_rightRows.map Grid.ofRows
private theorem box23068_5_gram5_right_eq : splitChild? row23068Orientation.signs box23068_5_gram5_run0 0 0 1 11 (34399307131785) true = box23068_5_gram5_right := by decide +kernel

private def box23068_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram5_left.bind (run row23068Orientation.signs 32 0xba81ba41b460a1b8b198a194a983604298b1ba716490b960a3b8429792b6b796b296719498b3769260427432b981ba71b3714321429792b6b796b296a18498b3b98198b384b1b371923191b0b960b4608430b075b762b35275327132b751b451b251b0514231764021303210))).map Grid.toRows)
private def box23068_5_gram6_run0 : Option (Grid 12) := box23068_5_gram6_run0Rows.map Grid.ofRows
private theorem box23068_5_gram6_run0_eq : (box23068_5_gram5_left.bind (run row23068Orientation.signs 32 0xba81ba41b460a1b8b198a194a983604298b1ba716490b960a3b8429792b6b796b296719498b3769260427432b981ba71b3714321429792b6b796b296a18498b3b98198b384b1b371923191b0b960b4608430b075b762b35275327132b751b451b251b0514231764021303210)) = box23068_5_gram6_run0 := by decide +kernel

private def box23068_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram6_run0.bind (run row23068Orientation.signs 22 0xba81ba41b460a1b8b198a194a983604298b1ba716490b960a3b8429792b6b796b296719498b3769260427432))).map Grid.toRows)
private def box23068_5_gram6_run32 : Option (Grid 12) := box23068_5_gram6_run32Rows.map Grid.ofRows
private theorem box23068_5_gram6_run32_eq : (box23068_5_gram6_run0.bind (run row23068Orientation.signs 22 0xba81ba41b460a1b8b198a194a983604298b1ba716490b960a3b8429792b6b796b296719498b3769260427432)) = box23068_5_gram6_run32 := by decide +kernel

private theorem box23068_5_gram6_run : box23068_5_gram5_left.bind (run row23068Orientation.signs 54 0xba81ba41b460a1b8b198a194a983604298b1ba716490b960a3b8429792b6b796b296719498b3769260427432b981ba71b3714321429792b6b796b296a18498b3b98198b384b1b371923191b0b960b4608430b075b762b35275327132b751b451b251b0514231764021303210) = box23068_5_gram6_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0xba81ba41b460a1b8b198a194a983604298b1ba716490b960a3b8429792b6b796b296719498b3769260427432b981ba71b3714321429792b6b796b296a18498b3b98198b384b1b371923191b0b960b4608430b075b762b35275327132b751b451b251b0514231764021303210 box23068_5_gram6_run0_eq (box23068_5_gram6_run32_eq)

def box23068_5_gram6 : Tree 12 := .close 54 0xba81ba41b460a1b8b198a194a983604298b1ba716490b960a3b8429792b6b796b296719498b3769260427432b981ba71b3714321429792b6b796b296a18498b3b98198b384b1b371923191b0b960b4608430b075b762b35275327132b751b451b251b0514231764021303210
private theorem box23068_5_gram6_checked : box23068_5_gram6.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram6_run (by decide +kernel)

private def box23068_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram5_right.bind (run row23068Orientation.signs 13 0x9541a18486b184b154b191b061b0b960b4608430b31085b1b051))).map Grid.toRows)
private def box23068_5_gram7_run0 : Option (Grid 12) := box23068_5_gram7_run0Rows.map Grid.ofRows
private theorem box23068_5_gram7_run0_eq : (box23068_5_gram5_right.bind (run row23068Orientation.signs 13 0x9541a18486b184b154b191b061b0b960b4608430b31085b1b051)) = box23068_5_gram7_run0 := by decide +kernel

private theorem box23068_5_gram7_run : box23068_5_gram5_right.bind (run row23068Orientation.signs 13 0x9541a18486b184b154b191b061b0b960b4608430b31085b1b051) = box23068_5_gram7_run0 :=
  box23068_5_gram7_run0_eq

private def box23068_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram7_run0 0 0 0 5 (173705417729477) false).map Grid.toRows)
private def box23068_5_gram7_left : Option (Grid 12) := box23068_5_gram7_leftRows.map Grid.ofRows
private theorem box23068_5_gram7_left_eq : splitChild? row23068Orientation.signs box23068_5_gram7_run0 0 0 0 5 (173705417729477) false = box23068_5_gram7_left := by decide +kernel

private def box23068_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram7_run0 0 0 0 5 (173705417729477) true).map Grid.toRows)
private def box23068_5_gram7_right : Option (Grid 12) := box23068_5_gram7_rightRows.map Grid.ofRows
private theorem box23068_5_gram7_right_eq : splitChild? row23068Orientation.signs box23068_5_gram7_run0 0 0 0 5 (173705417729477) true = box23068_5_gram7_right := by decide +kernel

private def box23068_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram7_left.bind (run row23068Orientation.signs 32 0x21b8b296829682a442a3a2738253a243b98184614231432161b0649021303210a3b86198429792b6b352605298b186b1b981ba71b751b251923165b091b04390b960b76076402130321061939853b762635260527132b251b051405165703250215095305310))).map Grid.toRows)
private def box23068_5_gram8_run0 : Option (Grid 12) := box23068_5_gram8_run0Rows.map Grid.ofRows
private theorem box23068_5_gram8_run0_eq : (box23068_5_gram7_left.bind (run row23068Orientation.signs 32 0x21b8b296829682a442a3a2738253a243b98184614231432161b0649021303210a3b86198429792b6b352605298b186b1b981ba71b751b251923165b091b04390b960b76076402130321061939853b762635260527132b251b051405165703250215095305310)) = box23068_5_gram8_run0 := by decide +kernel

private def box23068_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram8_run0.bind (run row23068Orientation.signs 19 0x21b8b296829682a442a3a2738253a243b98184614231432161b0649021303210a3b861984297))).map Grid.toRows)
private def box23068_5_gram8_run32 : Option (Grid 12) := box23068_5_gram8_run32Rows.map Grid.ofRows
private theorem box23068_5_gram8_run32_eq : (box23068_5_gram8_run0.bind (run row23068Orientation.signs 19 0x21b8b296829682a442a3a2738253a243b98184614231432161b0649021303210a3b861984297)) = box23068_5_gram8_run32 := by decide +kernel

private theorem box23068_5_gram8_run : box23068_5_gram7_left.bind (run row23068Orientation.signs 51 0x21b8b296829682a442a3a2738253a243b98184614231432161b0649021303210a3b86198429792b6b352605298b186b1b981ba71b751b251923165b091b04390b960b76076402130321061939853b762635260527132b251b051405165703250215095305310) = box23068_5_gram8_run32 :=
  run_from_eq row23068Orientation.signs 32 19 0x21b8b296829682a442a3a2738253a243b98184614231432161b0649021303210a3b86198429792b6b352605298b186b1b981ba71b751b251923165b091b04390b960b76076402130321061939853b762635260527132b251b051405165703250215095305310 box23068_5_gram8_run0_eq (box23068_5_gram8_run32_eq)

def box23068_5_gram8 : Tree 12 := .close 51 0x21b8b296829682a442a3a2738253a243b98184614231432161b0649021303210a3b86198429792b6b352605298b186b1b981ba71b751b251923165b091b04390b960b76076402130321061939853b762635260527132b251b051405165703250215095305310
private theorem box23068_5_gram8_checked : box23068_5_gram8.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram8_run (by decide +kernel)

private def box23068_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram7_right.bind (run row23068Orientation.signs 32 0xa342423143214390a3b8429792b6a273ba81b981ba71b7514051543191b0b960a3b8b79573957194a18498b3b3526052753274327132b981ba718461b751435195419231432191b061b0b960b76084303210429798b36593619392538053b762b35263527132703280b1b351b251b05195319231423165b043503250215095305310))).map Grid.toRows)
private def box23068_5_gram9_run0 : Option (Grid 12) := box23068_5_gram9_run0Rows.map Grid.ofRows
private theorem box23068_5_gram9_run0_eq : (box23068_5_gram7_right.bind (run row23068Orientation.signs 32 0xa342423143214390a3b8429792b6a273ba81b981ba71b7514051543191b0b960a3b8b79573957194a18498b3b3526052753274327132b981ba718461b751435195419231432191b061b0b960b76084303210429798b36593619392538053b762b35263527132703280b1b351b251b05195319231423165b043503250215095305310)) = box23068_5_gram9_run0 := by decide +kernel

private def box23068_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram9_run0.bind (run row23068Orientation.signs 32 0xa342423143214390a3b8429792b6a273ba81b981ba71b7514051543191b0b960a3b8b79573957194a18498b3b3526052753274327132b981ba718461b75143519541))).map Grid.toRows)
private def box23068_5_gram9_run32 : Option (Grid 12) := box23068_5_gram9_run32Rows.map Grid.ofRows
private theorem box23068_5_gram9_run32_eq : (box23068_5_gram9_run0.bind (run row23068Orientation.signs 32 0xa342423143214390a3b8429792b6a273ba81b981ba71b7514051543191b0b960a3b8b79573957194a18498b3b3526052753274327132b981ba718461b75143519541)) = box23068_5_gram9_run32 := by decide +kernel

private def box23068_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram9_run32.bind (run row23068Orientation.signs 1 0xa342))).map Grid.toRows)
private def box23068_5_gram9_run64 : Option (Grid 12) := box23068_5_gram9_run64Rows.map Grid.ofRows
private theorem box23068_5_gram9_run64_eq : (box23068_5_gram9_run32.bind (run row23068Orientation.signs 1 0xa342)) = box23068_5_gram9_run64 := by decide +kernel

private theorem box23068_5_gram9_run : box23068_5_gram7_right.bind (run row23068Orientation.signs 65 0xa342423143214390a3b8429792b6a273ba81b981ba71b7514051543191b0b960a3b8b79573957194a18498b3b3526052753274327132b981ba718461b751435195419231432191b061b0b960b76084303210429798b36593619392538053b762b35263527132703280b1b351b251b05195319231423165b043503250215095305310) = box23068_5_gram9_run64 :=
  run_from_eq row23068Orientation.signs 32 33 0xa342423143214390a3b8429792b6a273ba81b981ba71b7514051543191b0b960a3b8b79573957194a18498b3b3526052753274327132b981ba718461b751435195419231432191b061b0b960b76084303210429798b36593619392538053b762b35263527132703280b1b351b251b05195319231423165b043503250215095305310 box23068_5_gram9_run0_eq (run_from_eq row23068Orientation.signs 32 1 0xa342423143214390a3b8429792b6a273ba81b981ba71b7514051543191b0b960a3b8b79573957194a18498b3b3526052753274327132b981ba718461b75143519541 box23068_5_gram9_run32_eq (box23068_5_gram9_run64_eq))

def box23068_5_gram9 : Tree 12 := .close 65 0xa342423143214390a3b8429792b6a273ba81b981ba71b7514051543191b0b960a3b8b79573957194a18498b3b3526052753274327132b981ba718461b751435195419231432191b061b0b960b76084303210429798b36593619392538053b762b35263527132703280b1b351b251b05195319231423165b043503250215095305310
private theorem box23068_5_gram9_checked : box23068_5_gram9.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram9_run (by decide +kernel)

def box23068_5_gram7 : Tree 12 := .split 13 0x9541a18486b184b154b191b061b0b960b4608430b31085b1b051 0 5 (173705417729477) box23068_5_gram8 box23068_5_gram9
private theorem box23068_5_gram7_checked : box23068_5_gram7.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram7_run box23068_5_gram7_left_eq box23068_5_gram7_right_eq box23068_5_gram8_checked box23068_5_gram9_checked

def box23068_5_gram5 : Tree 12 := .split 29 0x719421536152703291b065707460764021303210215370322130321070947460764021303210713270324390213032104251b051405121505310 1 11 (34399307131785) box23068_5_gram6 box23068_5_gram7
private theorem box23068_5_gram5_checked : box23068_5_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram5_run box23068_5_gram5_left_eq box23068_5_gram5_right_eq box23068_5_gram6_checked box23068_5_gram7_checked

private def box23068_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram4_right.bind (run row23068Orientation.signs 10 0x7532713270323210215332102153215095305310))).map Grid.toRows)
private def box23068_5_gram10_run0 : Option (Grid 12) := box23068_5_gram10_run0Rows.map Grid.ofRows
private theorem box23068_5_gram10_run0_eq : (box23068_5_gram4_right.bind (run row23068Orientation.signs 10 0x7532713270323210215332102153215095305310)) = box23068_5_gram10_run0 := by decide +kernel

private theorem box23068_5_gram10_run : box23068_5_gram4_right.bind (run row23068Orientation.signs 10 0x7532713270323210215332102153215095305310) = box23068_5_gram10_run0 :=
  box23068_5_gram10_run0_eq

private def box23068_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram10_run0 0 0 1 11 (34399307131785) false).map Grid.toRows)
private def box23068_5_gram10_left : Option (Grid 12) := box23068_5_gram10_leftRows.map Grid.ofRows
private theorem box23068_5_gram10_left_eq : splitChild? row23068Orientation.signs box23068_5_gram10_run0 0 0 1 11 (34399307131785) false = box23068_5_gram10_left := by decide +kernel

private def box23068_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram10_run0 0 0 1 11 (34399307131785) true).map Grid.toRows)
private def box23068_5_gram10_right : Option (Grid 12) := box23068_5_gram10_rightRows.map Grid.ofRows
private theorem box23068_5_gram10_right_eq : splitChild? row23068Orientation.signs box23068_5_gram10_run0 0 0 1 11 (34399307131785) true = box23068_5_gram10_right := by decide +kernel

private def box23068_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram10_left.bind (run row23068Orientation.signs 24 0x4097709440937453904390b14351543143214390b96042b5b09595b154b190b14391953191b0b960b460b052b251b051))).map Grid.toRows)
private def box23068_5_gram11_run0 : Option (Grid 12) := box23068_5_gram11_run0Rows.map Grid.ofRows
private theorem box23068_5_gram11_run0_eq : (box23068_5_gram10_left.bind (run row23068Orientation.signs 24 0x4097709440937453904390b14351543143214390b96042b5b09595b154b190b14391953191b0b960b460b052b251b051)) = box23068_5_gram11_run0 := by decide +kernel

private theorem box23068_5_gram11_run : box23068_5_gram10_left.bind (run row23068Orientation.signs 24 0x4097709440937453904390b14351543143214390b96042b5b09595b154b190b14391953191b0b960b460b052b251b051) = box23068_5_gram11_run0 :=
  box23068_5_gram11_run0_eq

def box23068_5_gram11 : Tree 12 := .close 24 0x4097709440937453904390b14351543143214390b96042b5b09595b154b190b14391953191b0b960b460b052b251b051
private theorem box23068_5_gram11_checked : box23068_5_gram11.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram11_run (by decide +kernel)

private def box23068_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram10_right.bind (run row23068Orientation.signs 32 0x71a4a194a97474a3a3b8a1b8ba71b371b7957194a184745384b1b981b751b45143515431b760b79671947094985374537643b9814351954163b998b354b14391b351953191b0b960b460b310b35285b1b251b051))).map Grid.toRows)
private def box23068_5_gram12_run0 : Option (Grid 12) := box23068_5_gram12_run0Rows.map Grid.ofRows
private theorem box23068_5_gram12_run0_eq : (box23068_5_gram10_right.bind (run row23068Orientation.signs 32 0x71a4a194a97474a3a3b8a1b8ba71b371b7957194a184745384b1b981b751b45143515431b760b79671947094985374537643b9814351954163b998b354b14391b351953191b0b960b460b310b35285b1b251b051)) = box23068_5_gram12_run0 := by decide +kernel

private def box23068_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram12_run0.bind (run row23068Orientation.signs 10 0x71a4a194a97474a3a3b8a1b8ba71b371b7957194))).map Grid.toRows)
private def box23068_5_gram12_run32 : Option (Grid 12) := box23068_5_gram12_run32Rows.map Grid.ofRows
private theorem box23068_5_gram12_run32_eq : (box23068_5_gram12_run0.bind (run row23068Orientation.signs 10 0x71a4a194a97474a3a3b8a1b8ba71b371b7957194)) = box23068_5_gram12_run32 := by decide +kernel

private theorem box23068_5_gram12_run : box23068_5_gram10_right.bind (run row23068Orientation.signs 42 0x71a4a194a97474a3a3b8a1b8ba71b371b7957194a184745384b1b981b751b45143515431b760b79671947094985374537643b9814351954163b998b354b14391b351953191b0b960b460b310b35285b1b251b051) = box23068_5_gram12_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0x71a4a194a97474a3a3b8a1b8ba71b371b7957194a184745384b1b981b751b45143515431b760b79671947094985374537643b9814351954163b998b354b14391b351953191b0b960b460b310b35285b1b251b051 box23068_5_gram12_run0_eq (box23068_5_gram12_run32_eq)

def box23068_5_gram12 : Tree 12 := .close 42 0x71a4a194a97474a3a3b8a1b8ba71b371b7957194a184745384b1b981b751b45143515431b760b79671947094985374537643b9814351954163b998b354b14391b351953191b0b960b460b310b35285b1b251b051
private theorem box23068_5_gram12_checked : box23068_5_gram12.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram12_run (by decide +kernel)

def box23068_5_gram10 : Tree 12 := .split 10 0x7532713270323210215332102153215095305310 1 11 (34399307131785) box23068_5_gram11 box23068_5_gram12
private theorem box23068_5_gram10_checked : box23068_5_gram10.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram10_run box23068_5_gram10_left_eq box23068_5_gram10_right_eq box23068_5_gram11_checked box23068_5_gram12_checked

def box23068_5_gram4 : Tree 12 := .split 5 0xb96054b1b941b460b051 0 5 (184471778013021) box23068_5_gram5 box23068_5_gram10
theorem box23068_5_gram4_checked : box23068_5_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram4_run box23068_5_gram4_left_eq box23068_5_gram4_right_eq box23068_5_gram5_checked box23068_5_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
