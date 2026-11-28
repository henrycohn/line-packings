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
private def box23068_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram30_right.bind (run row23068Orientation.signs 18 0xb73285b1b78161b5b1858753b25385b1b38161b082b5b18585b1b251b05181b5b185ba81))).map Grid.toRows)
private def box23068_5_gram44_run0 : Option (Grid 12) := box23068_5_gram44_run0Rows.map Grid.ofRows
private theorem box23068_5_gram44_run0_eq : (box23068_5_gram30_right.bind (run row23068Orientation.signs 18 0xb73285b1b78161b5b1858753b25385b1b38161b082b5b18585b1b251b05181b5b185ba81)) = box23068_5_gram44_run0 := by decide +kernel

private theorem box23068_5_gram44_run : box23068_5_gram30_right.bind (run row23068Orientation.signs 18 0xb73285b1b78161b5b1858753b25385b1b38161b082b5b18585b1b251b05181b5b185ba81) = box23068_5_gram44_run0 :=
  box23068_5_gram44_run0_eq

private def box23068_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram44_run0 0 0 0 5 (184471778013021) false).map Grid.toRows)
private def box23068_5_gram44_left : Option (Grid 12) := box23068_5_gram44_leftRows.map Grid.ofRows
private theorem box23068_5_gram44_left_eq : splitChild? row23068Orientation.signs box23068_5_gram44_run0 0 0 0 5 (184471778013021) false = box23068_5_gram44_left := by decide +kernel

private def box23068_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram44_run0 0 0 0 5 (184471778013021) true).map Grid.toRows)
private def box23068_5_gram44_right : Option (Grid 12) := box23068_5_gram44_rightRows.map Grid.ofRows
private theorem box23068_5_gram44_right_eq : splitChild? row23068Orientation.signs box23068_5_gram44_run0 0 0 0 5 (184471778013021) true = box23068_5_gram44_right := by decide +kernel

private def box23068_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram44_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_5_gram45_run0 : Option (Grid 12) := box23068_5_gram45_run0Rows.map Grid.ofRows
private theorem box23068_5_gram45_run0_eq : (box23068_5_gram44_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_5_gram45_run0 := by decide +kernel

private theorem box23068_5_gram45_run : box23068_5_gram44_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_5_gram45_run0 :=
  box23068_5_gram45_run0_eq

def box23068_5_gram45 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_5_gram45_checked : box23068_5_gram45.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram45_run (by decide +kernel)

private def box23068_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram44_right.bind (run row23068Orientation.signs 32 0x719474b1b751719474b1b751719474b1b751b7a8719487537532713274b1b7513210719474b1b7517194713274b1a581b7517194a1842153753274b1b75184513210b7a871948753215375327132b46091603210215354b1406161b0b960b4603210a3b861b52153b351b051215065105310))).map Grid.toRows)
private def box23068_5_gram46_run0 : Option (Grid 12) := box23068_5_gram46_run0Rows.map Grid.ofRows
private theorem box23068_5_gram46_run0_eq : (box23068_5_gram44_right.bind (run row23068Orientation.signs 32 0x719474b1b751719474b1b751719474b1b751b7a8719487537532713274b1b7513210719474b1b7517194713274b1a581b7517194a1842153753274b1b75184513210b7a871948753215375327132b46091603210215354b1406161b0b960b4603210a3b861b52153b351b051215065105310)) = box23068_5_gram46_run0 := by decide +kernel

private def box23068_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram46_run0.bind (run row23068Orientation.signs 25 0x719474b1b751719474b1b751719474b1b751b7a8719487537532713274b1b7513210719474b1b7517194713274b1a581b751))).map Grid.toRows)
private def box23068_5_gram46_run32 : Option (Grid 12) := box23068_5_gram46_run32Rows.map Grid.ofRows
private theorem box23068_5_gram46_run32_eq : (box23068_5_gram46_run0.bind (run row23068Orientation.signs 25 0x719474b1b751719474b1b751719474b1b751b7a8719487537532713274b1b7513210719474b1b7517194713274b1a581b751)) = box23068_5_gram46_run32 := by decide +kernel

private theorem box23068_5_gram46_run : box23068_5_gram44_right.bind (run row23068Orientation.signs 57 0x719474b1b751719474b1b751719474b1b751b7a8719487537532713274b1b7513210719474b1b7517194713274b1a581b7517194a1842153753274b1b75184513210b7a871948753215375327132b46091603210215354b1406161b0b960b4603210a3b861b52153b351b051215065105310) = box23068_5_gram46_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0x719474b1b751719474b1b751719474b1b751b7a8719487537532713274b1b7513210719474b1b7517194713274b1a581b7517194a1842153753274b1b75184513210b7a871948753215375327132b46091603210215354b1406161b0b960b4603210a3b861b52153b351b051215065105310 box23068_5_gram46_run0_eq (box23068_5_gram46_run32_eq)

private def box23068_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram46_run32 0 0 1 11 (121404458775464) false).map Grid.toRows)
private def box23068_5_gram46_left : Option (Grid 12) := box23068_5_gram46_leftRows.map Grid.ofRows
private theorem box23068_5_gram46_left_eq : splitChild? row23068Orientation.signs box23068_5_gram46_run32 0 0 1 11 (121404458775464) false = box23068_5_gram46_left := by decide +kernel

private def box23068_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram46_run32 0 0 1 11 (121404458775464) true).map Grid.toRows)
private def box23068_5_gram46_right : Option (Grid 12) := box23068_5_gram46_rightRows.map Grid.ofRows
private theorem box23068_5_gram46_right_eq : splitChild? row23068Orientation.signs box23068_5_gram46_run32 0 0 1 11 (121404458775464) true = box23068_5_gram46_right := by decide +kernel

private def box23068_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram46_left.bind (run row23068Orientation.signs 32 0x824184212130321084a742a7218787a57194a573a273a25374b1a581b75187514250b7a8429771b5a3857194a164a57374b1a581ba71b751875192b0b460a6b8b7a8a3857194a184a53286b184b174b1a581ba714061b751845191b061b0b490b960b460b7a861b5a3857194a1848753825385b165b184b174b154b1b751b05191b0))).map Grid.toRows)
private def box23068_5_gram47_run0 : Option (Grid 12) := box23068_5_gram47_run0Rows.map Grid.ofRows
private theorem box23068_5_gram47_run0_eq : (box23068_5_gram46_left.bind (run row23068Orientation.signs 32 0x824184212130321084a742a7218787a57194a573a273a25374b1a581b75187514250b7a8429771b5a3857194a164a57374b1a581ba71b751875192b0b460a6b8b7a8a3857194a184a53286b184b174b1a581ba714061b751845191b061b0b490b960b460b7a861b5a3857194a1848753825385b165b184b174b154b1b751b05191b0)) = box23068_5_gram47_run0 := by decide +kernel

private def box23068_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram47_run0.bind (run row23068Orientation.signs 32 0x824184212130321084a742a7218787a57194a573a273a25374b1a581b75187514250b7a8429771b5a3857194a164a57374b1a581ba71b751875192b0b460a6b8b7a8))).map Grid.toRows)
private def box23068_5_gram47_run32 : Option (Grid 12) := box23068_5_gram47_run32Rows.map Grid.ofRows
private theorem box23068_5_gram47_run32_eq : (box23068_5_gram47_run0.bind (run row23068Orientation.signs 32 0x824184212130321084a742a7218787a57194a573a273a25374b1a581b75187514250b7a8429771b5a3857194a164a57374b1a581ba71b751875192b0b460a6b8b7a8)) = box23068_5_gram47_run32 := by decide +kernel

private def box23068_5_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram47_run32.bind (run row23068Orientation.signs 1 0x8241))).map Grid.toRows)
private def box23068_5_gram47_run64 : Option (Grid 12) := box23068_5_gram47_run64Rows.map Grid.ofRows
private theorem box23068_5_gram47_run64_eq : (box23068_5_gram47_run32.bind (run row23068Orientation.signs 1 0x8241)) = box23068_5_gram47_run64 := by decide +kernel

private theorem box23068_5_gram47_run : box23068_5_gram46_left.bind (run row23068Orientation.signs 65 0x824184212130321084a742a7218787a57194a573a273a25374b1a581b75187514250b7a8429771b5a3857194a164a57374b1a581ba71b751875192b0b460a6b8b7a8a3857194a184a53286b184b174b1a581ba714061b751845191b061b0b490b960b460b7a861b5a3857194a1848753825385b165b184b174b154b1b751b05191b0) = box23068_5_gram47_run64 :=
  run_from_eq row23068Orientation.signs 32 33 0x824184212130321084a742a7218787a57194a573a273a25374b1a581b75187514250b7a8429771b5a3857194a164a57374b1a581ba71b751875192b0b460a6b8b7a8a3857194a184a53286b184b174b1a581ba714061b751845191b061b0b490b960b460b7a861b5a3857194a1848753825385b165b184b174b154b1b751b05191b0 box23068_5_gram47_run0_eq (run_from_eq row23068Orientation.signs 32 1 0x824184212130321084a742a7218787a57194a573a273a25374b1a581b75187514250b7a8429771b5a3857194a164a57374b1a581ba71b751875192b0b460a6b8b7a8 box23068_5_gram47_run32_eq (box23068_5_gram47_run64_eq))

def box23068_5_gram47 : Tree 12 := .close 65 0x824184212130321084a742a7218787a57194a573a273a25374b1a581b75187514250b7a8429771b5a3857194a164a57374b1a581ba71b751875192b0b460a6b8b7a8a3857194a184a53286b184b174b1a581ba714061b751845191b061b0b490b960b460b7a861b5a3857194a1848753825385b165b184b174b154b1b751b05191b0
private theorem box23068_5_gram47_checked : box23068_5_gram47.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram47_run (by decide +kernel)

private def box23068_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram46_right.bind (run row23068Orientation.signs 3 0xb851853181b5))).map Grid.toRows)
private def box23068_5_gram48_run0 : Option (Grid 12) := box23068_5_gram48_run0Rows.map Grid.ofRows
private theorem box23068_5_gram48_run0_eq : (box23068_5_gram46_right.bind (run row23068Orientation.signs 3 0xb851853181b5)) = box23068_5_gram48_run0 := by decide +kernel

private theorem box23068_5_gram48_run : box23068_5_gram46_right.bind (run row23068Orientation.signs 3 0xb851853181b5) = box23068_5_gram48_run0 :=
  box23068_5_gram48_run0_eq

def box23068_5_gram48 : Tree 12 := .close 3 0xb851853181b5
private theorem box23068_5_gram48_checked : box23068_5_gram48.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram48_run (by decide +kernel)

def box23068_5_gram46 : Tree 12 := .split 57 0x719474b1b751719474b1b751719474b1b751b7a8719487537532713274b1b7513210719474b1b7517194713274b1a581b7517194a1842153753274b1b75184513210b7a871948753215375327132b46091603210215354b1406161b0b960b4603210a3b861b52153b351b051215065105310 1 11 (121404458775464) box23068_5_gram47 box23068_5_gram48
private theorem box23068_5_gram46_checked : box23068_5_gram46.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram46_run box23068_5_gram46_left_eq box23068_5_gram46_right_eq box23068_5_gram47_checked box23068_5_gram48_checked

def box23068_5_gram44 : Tree 12 := .split 18 0xb73285b1b78161b5b1858753b25385b1b38161b082b5b18585b1b251b05181b5b185ba81 0 5 (184471778013021) box23068_5_gram45 box23068_5_gram46
theorem box23068_5_gram44_checked : box23068_5_gram44.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram44_run box23068_5_gram44_left_eq box23068_5_gram44_right_eq box23068_5_gram45_checked box23068_5_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
