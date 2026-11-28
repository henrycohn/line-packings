module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.Bounds

/-! # Gram checks for row 23068 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051))).map Grid.toRows)
private def box23068_4_gram4_run0 : Option (Grid 12) := box23068_4_gram4_run0Rows.map Grid.ofRows
private theorem box23068_4_gram4_run0_eq : (box23068_4_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051)) = box23068_4_gram4_run0 := by decide +kernel

private theorem box23068_4_gram4_run : box23068_4_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051) = box23068_4_gram4_run0 :=
  box23068_4_gram4_run0_eq

private def box23068_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram4_run0 0 0 0 5 (184088319321446) false).map Grid.toRows)
private def box23068_4_gram4_left : Option (Grid 12) := box23068_4_gram4_leftRows.map Grid.ofRows
private theorem box23068_4_gram4_left_eq : splitChild? row23068Orientation.signs box23068_4_gram4_run0 0 0 0 5 (184088319321446) false = box23068_4_gram4_left := by decide +kernel

private def box23068_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram4_run0 0 0 0 5 (184088319321446) true).map Grid.toRows)
private def box23068_4_gram4_right : Option (Grid 12) := box23068_4_gram4_rightRows.map Grid.ofRows
private theorem box23068_4_gram4_right_eq : splitChild? row23068Orientation.signs box23068_4_gram4_run0 0 0 0 5 (184088319321446) true = box23068_4_gram4_right := by decide +kernel

private def box23068_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram4_left.bind (run row23068Orientation.signs 22 0x70947194215361527132703274607640213032107094703291b04390213032104251b0514051657021505310))).map Grid.toRows)
private def box23068_4_gram5_run0 : Option (Grid 12) := box23068_4_gram5_run0Rows.map Grid.ofRows
private theorem box23068_4_gram5_run0_eq : (box23068_4_gram4_left.bind (run row23068Orientation.signs 22 0x70947194215361527132703274607640213032107094703291b04390213032104251b0514051657021505310)) = box23068_4_gram5_run0 := by decide +kernel

private theorem box23068_4_gram5_run : box23068_4_gram4_left.bind (run row23068Orientation.signs 22 0x70947194215361527132703274607640213032107094703291b04390213032104251b0514051657021505310) = box23068_4_gram5_run0 :=
  box23068_4_gram5_run0_eq

private def box23068_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram5_run0 0 0 1 11 (33468502796932) false).map Grid.toRows)
private def box23068_4_gram5_left : Option (Grid 12) := box23068_4_gram5_leftRows.map Grid.ofRows
private theorem box23068_4_gram5_left_eq : splitChild? row23068Orientation.signs box23068_4_gram5_run0 0 0 1 11 (33468502796932) false = box23068_4_gram5_left := by decide +kernel

private def box23068_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram5_run0 0 0 1 11 (33468502796932) true).map Grid.toRows)
private def box23068_4_gram5_right : Option (Grid 12) := box23068_4_gram5_rightRows.map Grid.ofRows
private theorem box23068_4_gram5_right_eq : splitChild? row23068Orientation.signs box23068_4_gram5_run0 0 0 1 11 (33468502796932) true = box23068_4_gram5_right := by decide +kernel

private def box23068_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram5_left.bind (run row23068Orientation.signs 32 0xb790b970b960b71071a8a194b762b0526042a9b187b1ba81b981ba7181b991b8429792b6b796b296a194719498b37432a9b1ba81b9814351ba414321a18498b3425384b154b1b371923191b0b960b46043508430b075b762b3527532713254b180b1b751b451b251b0514231764021303210))).map Grid.toRows)
private def box23068_4_gram6_run0 : Option (Grid 12) := box23068_4_gram6_run0Rows.map Grid.ofRows
private theorem box23068_4_gram6_run0_eq : (box23068_4_gram5_left.bind (run row23068Orientation.signs 32 0xb790b970b960b71071a8a194b762b0526042a9b187b1ba81b981ba7181b991b8429792b6b796b296a194719498b37432a9b1ba81b9814351ba414321a18498b3425384b154b1b371923191b0b960b46043508430b075b762b3527532713254b180b1b751b451b251b0514231764021303210)) = box23068_4_gram6_run0 := by decide +kernel

private def box23068_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram6_run0.bind (run row23068Orientation.signs 25 0xb790b970b960b71071a8a194b762b0526042a9b187b1ba81b981ba7181b991b8429792b6b796b296a194719498b37432a9b1))).map Grid.toRows)
private def box23068_4_gram6_run32 : Option (Grid 12) := box23068_4_gram6_run32Rows.map Grid.ofRows
private theorem box23068_4_gram6_run32_eq : (box23068_4_gram6_run0.bind (run row23068Orientation.signs 25 0xb790b970b960b71071a8a194b762b0526042a9b187b1ba81b981ba7181b991b8429792b6b796b296a194719498b37432a9b1)) = box23068_4_gram6_run32 := by decide +kernel

private theorem box23068_4_gram6_run : box23068_4_gram5_left.bind (run row23068Orientation.signs 57 0xb790b970b960b71071a8a194b762b0526042a9b187b1ba81b981ba7181b991b8429792b6b796b296a194719498b37432a9b1ba81b9814351ba414321a18498b3425384b154b1b371923191b0b960b46043508430b075b762b3527532713254b180b1b751b451b251b0514231764021303210) = box23068_4_gram6_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0xb790b970b960b71071a8a194b762b0526042a9b187b1ba81b981ba7181b991b8429792b6b796b296a194719498b37432a9b1ba81b9814351ba414321a18498b3425384b154b1b371923191b0b960b46043508430b075b762b3527532713254b180b1b751b451b251b0514231764021303210 box23068_4_gram6_run0_eq (box23068_4_gram6_run32_eq)

def box23068_4_gram6 : Tree 12 := .close 57 0xb790b970b960b71071a8a194b762b0526042a9b187b1ba81b981ba7181b991b8429792b6b796b296a194719498b37432a9b1ba81b9814351ba414321a18498b3425384b154b1b371923191b0b960b46043508430b075b762b3527532713254b180b1b751b451b251b0514231764021303210
private theorem box23068_4_gram6_checked : box23068_4_gram6.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram6_run (by decide +kernel)

private def box23068_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram5_right.bind (run row23068Orientation.signs 29 0x429792b6b981ba71a184985384619541b76098b3b76286b154b1b751923191b061b0b960b4608430b310b21085b1b251b0514231764021303210))).map Grid.toRows)
private def box23068_4_gram7_run0 : Option (Grid 12) := box23068_4_gram7_run0Rows.map Grid.ofRows
private theorem box23068_4_gram7_run0_eq : (box23068_4_gram5_right.bind (run row23068Orientation.signs 29 0x429792b6b981ba71a184985384619541b76098b3b76286b154b1b751923191b061b0b960b4608430b310b21085b1b251b0514231764021303210)) = box23068_4_gram7_run0 := by decide +kernel

private theorem box23068_4_gram7_run : box23068_4_gram5_right.bind (run row23068Orientation.signs 29 0x429792b6b981ba71a184985384619541b76098b3b76286b154b1b751923191b061b0b960b4608430b310b21085b1b251b0514231764021303210) = box23068_4_gram7_run0 :=
  box23068_4_gram7_run0_eq

private def box23068_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram7_run0 0 0 0 5 (173314947645580) false).map Grid.toRows)
private def box23068_4_gram7_left : Option (Grid 12) := box23068_4_gram7_leftRows.map Grid.ofRows
private theorem box23068_4_gram7_left_eq : splitChild? row23068Orientation.signs box23068_4_gram7_run0 0 0 0 5 (173314947645580) false = box23068_4_gram7_left := by decide +kernel

private def box23068_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram7_run0 0 0 0 5 (173314947645580) true).map Grid.toRows)
private def box23068_4_gram7_right : Option (Grid 12) := box23068_4_gram7_rightRows.map Grid.ofRows
private theorem box23068_4_gram7_right_eq : splitChild? row23068Orientation.signs box23068_4_gram7_run0 0 0 0 5 (173314947645580) true = box23068_4_gram7_right := by decide +kernel

private def box23068_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram7_left.bind (run row23068Orientation.signs 32 0xa273a243a34242317321432121303210a3b8429792b67194a273b3527432b981ba71b25192314231432191b04390b960b760764021303210a3b87194709442739853b3526052743271324351b251b0514051432165704350325021505310))).map Grid.toRows)
private def box23068_4_gram8_run0 : Option (Grid 12) := box23068_4_gram8_run0Rows.map Grid.ofRows
private theorem box23068_4_gram8_run0_eq : (box23068_4_gram7_left.bind (run row23068Orientation.signs 32 0xa273a243a34242317321432121303210a3b8429792b67194a273b3527432b981ba71b25192314231432191b04390b960b760764021303210a3b87194709442739853b3526052743271324351b251b0514051432165704350325021505310)) = box23068_4_gram8_run0 := by decide +kernel

private def box23068_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram8_run0.bind (run row23068Orientation.signs 15 0xa273a243a34242317321432121303210a3b8429792b67194a273b3527432))).map Grid.toRows)
private def box23068_4_gram8_run32 : Option (Grid 12) := box23068_4_gram8_run32Rows.map Grid.ofRows
private theorem box23068_4_gram8_run32_eq : (box23068_4_gram8_run0.bind (run row23068Orientation.signs 15 0xa273a243a34242317321432121303210a3b8429792b67194a273b3527432)) = box23068_4_gram8_run32 := by decide +kernel

private theorem box23068_4_gram8_run : box23068_4_gram7_left.bind (run row23068Orientation.signs 47 0xa273a243a34242317321432121303210a3b8429792b67194a273b3527432b981ba71b25192314231432191b04390b960b760764021303210a3b87194709442739853b3526052743271324351b251b0514051432165704350325021505310) = box23068_4_gram8_run32 :=
  run_from_eq row23068Orientation.signs 32 15 0xa273a243a34242317321432121303210a3b8429792b67194a273b3527432b981ba71b25192314231432191b04390b960b760764021303210a3b87194709442739853b3526052743271324351b251b0514051432165704350325021505310 box23068_4_gram8_run0_eq (box23068_4_gram8_run32_eq)

def box23068_4_gram8 : Tree 12 := .close 47 0xa273a243a34242317321432121303210a3b8429792b67194a273b3527432b981ba71b25192314231432191b04390b960b760764021303210a3b87194709442739853b3526052743271324351b251b0514051432165704350325021505310
private theorem box23068_4_gram8_checked : box23068_4_gram8.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram8_run (by decide +kernel)

private def box23068_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram7_right.bind (run row23068Orientation.signs 32 0xa273a243a342423143214390a3b8429792b67395a2737532b981ba71b751405195415431923191b0b9603210a3b8719498b3b352753274327132b3514351b251b05195314231432143503250215095305310))).map Grid.toRows)
private def box23068_4_gram9_run0 : Option (Grid 12) := box23068_4_gram9_run0Rows.map Grid.ofRows
private theorem box23068_4_gram9_run0_eq : (box23068_4_gram7_right.bind (run row23068Orientation.signs 32 0xa273a243a342423143214390a3b8429792b67395a2737532b981ba71b751405195415431923191b0b9603210a3b8719498b3b352753274327132b3514351b251b05195314231432143503250215095305310)) = box23068_4_gram9_run0 := by decide +kernel

private def box23068_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram9_run0.bind (run row23068Orientation.signs 9 0xa273a243a342423143214390a3b8429792b6))).map Grid.toRows)
private def box23068_4_gram9_run32 : Option (Grid 12) := box23068_4_gram9_run32Rows.map Grid.ofRows
private theorem box23068_4_gram9_run32_eq : (box23068_4_gram9_run0.bind (run row23068Orientation.signs 9 0xa273a243a342423143214390a3b8429792b6)) = box23068_4_gram9_run32 := by decide +kernel

private theorem box23068_4_gram9_run : box23068_4_gram7_right.bind (run row23068Orientation.signs 41 0xa273a243a342423143214390a3b8429792b67395a2737532b981ba71b751405195415431923191b0b9603210a3b8719498b3b352753274327132b3514351b251b05195314231432143503250215095305310) = box23068_4_gram9_run32 :=
  run_from_eq row23068Orientation.signs 32 9 0xa273a243a342423143214390a3b8429792b67395a2737532b981ba71b751405195415431923191b0b9603210a3b8719498b3b352753274327132b3514351b251b05195314231432143503250215095305310 box23068_4_gram9_run0_eq (box23068_4_gram9_run32_eq)

def box23068_4_gram9 : Tree 12 := .close 41 0xa273a243a342423143214390a3b8429792b67395a2737532b981ba71b751405195415431923191b0b9603210a3b8719498b3b352753274327132b3514351b251b05195314231432143503250215095305310
private theorem box23068_4_gram9_checked : box23068_4_gram9.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box23068_4_gram9_run (by decide +kernel)

def box23068_4_gram7 : Tree 12 := .split 29 0x429792b6b981ba71a184985384619541b76098b3b76286b154b1b751923191b061b0b960b4608430b310b21085b1b251b0514231764021303210 0 5 (173314947645580) box23068_4_gram8 box23068_4_gram9
private theorem box23068_4_gram7_checked : box23068_4_gram7.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram7_run box23068_4_gram7_left_eq box23068_4_gram7_right_eq box23068_4_gram8_checked box23068_4_gram9_checked

def box23068_4_gram5 : Tree 12 := .split 22 0x70947194215361527132703274607640213032107094703291b04390213032104251b0514051657021505310 1 11 (33468502796932) box23068_4_gram6 box23068_4_gram7
private theorem box23068_4_gram5_checked : box23068_4_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_4_gram5_run box23068_4_gram5_left_eq box23068_4_gram5_right_eq box23068_4_gram6_checked box23068_4_gram7_checked

private def box23068_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram4_right.bind (run row23068Orientation.signs 7 0x3210215332102153215095305310))).map Grid.toRows)
private def box23068_4_gram10_run0 : Option (Grid 12) := box23068_4_gram10_run0Rows.map Grid.ofRows
private theorem box23068_4_gram10_run0_eq : (box23068_4_gram4_right.bind (run row23068Orientation.signs 7 0x3210215332102153215095305310)) = box23068_4_gram10_run0 := by decide +kernel

private theorem box23068_4_gram10_run : box23068_4_gram4_right.bind (run row23068Orientation.signs 7 0x3210215332102153215095305310) = box23068_4_gram10_run0 :=
  box23068_4_gram10_run0_eq

private def box23068_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram10_run0 0 0 1 11 (33468502796932) false).map Grid.toRows)
private def box23068_4_gram10_left : Option (Grid 12) := box23068_4_gram10_leftRows.map Grid.ofRows
private theorem box23068_4_gram10_left_eq : splitChild? row23068Orientation.signs box23068_4_gram10_run0 0 0 1 11 (33468502796932) false = box23068_4_gram10_left := by decide +kernel

private def box23068_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram10_run0 0 0 1 11 (33468502796932) true).map Grid.toRows)
private def box23068_4_gram10_right : Option (Grid 12) := box23068_4_gram10_rightRows.map Grid.ofRows
private theorem box23068_4_gram10_right_eq : splitChild? row23068Orientation.signs box23068_4_gram10_run0 0 0 1 11 (33468502796932) true = box23068_4_gram10_right := by decide +kernel

private def box23068_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram10_left.bind (run row23068Orientation.signs 24 0x984398b184b1b45143515431432191b0b4904390b96042b5b09595b154b190b14391953191b0b960b460b052b251b051))).map Grid.toRows)
private def box23068_4_gram11_run0 : Option (Grid 12) := box23068_4_gram11_run0Rows.map Grid.ofRows
private theorem box23068_4_gram11_run0_eq : (box23068_4_gram10_left.bind (run row23068Orientation.signs 24 0x984398b184b1b45143515431432191b0b4904390b96042b5b09595b154b190b14391953191b0b960b460b052b251b051)) = box23068_4_gram11_run0 := by decide +kernel

private theorem box23068_4_gram11_run : box23068_4_gram10_left.bind (run row23068Orientation.signs 24 0x984398b184b1b45143515431432191b0b4904390b96042b5b09595b154b190b14391953191b0b960b460b052b251b051) = box23068_4_gram11_run0 :=
  box23068_4_gram11_run0_eq

def box23068_4_gram11 : Tree 12 := .close 24 0x984398b184b1b45143515431432191b0b4904390b96042b5b09595b154b190b14391953191b0b960b460b052b251b051
private theorem box23068_4_gram11_checked : box23068_4_gram11.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram11_run (by decide +kernel)

private def box23068_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram10_right.bind (run row23068Orientation.signs 32 0x71a88795a194a9537532713295b185b981b9a9b8a3b891b8a57398b1b981ba41a184985395b184b1b351a541953191b0b960b4608430b31085b180b1b451b051))).map Grid.toRows)
private def box23068_4_gram12_run0 : Option (Grid 12) := box23068_4_gram12_run0Rows.map Grid.ofRows
private theorem box23068_4_gram12_run0_eq : (box23068_4_gram10_right.bind (run row23068Orientation.signs 32 0x71a88795a194a9537532713295b185b981b9a9b8a3b891b8a57398b1b981ba41a184985395b184b1b351a541953191b0b960b4608430b31085b180b1b451b051)) = box23068_4_gram12_run0 := by decide +kernel

private theorem box23068_4_gram12_run : box23068_4_gram10_right.bind (run row23068Orientation.signs 32 0x71a88795a194a9537532713295b185b981b9a9b8a3b891b8a57398b1b981ba41a184985395b184b1b351a541953191b0b960b4608430b31085b180b1b451b051) = box23068_4_gram12_run0 :=
  box23068_4_gram12_run0_eq

def box23068_4_gram12 : Tree 12 := .close 32 0x71a88795a194a9537532713295b185b981b9a9b8a3b891b8a57398b1b981ba41a184985395b184b1b351a541953191b0b960b4608430b31085b180b1b451b051
private theorem box23068_4_gram12_checked : box23068_4_gram12.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box23068_4_gram12_run (by decide +kernel)

def box23068_4_gram10 : Tree 12 := .split 7 0x3210215332102153215095305310 1 11 (33468502796932) box23068_4_gram11 box23068_4_gram12
private theorem box23068_4_gram10_checked : box23068_4_gram10.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram10_run box23068_4_gram10_left_eq box23068_4_gram10_right_eq box23068_4_gram11_checked box23068_4_gram12_checked

def box23068_4_gram4 : Tree 12 := .split 5 0xb96054b1b941b460b051 0 5 (184088319321446) box23068_4_gram5 box23068_4_gram10
theorem box23068_4_gram4_checked : box23068_4_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_4_gram4_run box23068_4_gram4_left_eq box23068_4_gram4_right_eq box23068_4_gram5_checked box23068_4_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
