module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15

/-! # Ordered-face row 30327

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30327 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30327_0) (box30327_1)) (.split (204896190859312) (box30327_2) (box30327_3))) (.split (206004498580110) (.split (205635062673177) (box30327_4) (box30327_5)) (.split (206373934487043) (box30327_6) (box30327_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30327_8) (box30327_9)) (.split (207851678114774) (box30327_10) (box30327_11))) (.split (208959985835573) (.split (208590549928640) (box30327_12) (box30327_13)) (.split (209329421742506) (box30327_14) (box30327_15))))

theorem tree30327_checked : tree30327.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30327_0_checked box30327_1_checked) (CoherenceTree.withAngles_split_of box30327_2_checked box30327_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30327_4_checked box30327_5_checked) (CoherenceTree.withAngles_split_of box30327_6_checked box30327_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30327_8_checked box30327_9_checked) (CoherenceTree.withAngles_split_of box30327_10_checked box30327_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30327_12_checked box30327_13_checked) (CoherenceTree.withAngles_split_of box30327_14_checked box30327_15_checked))))

def case30327 : FaceCase 12 Order12.bounds tab12 where
  index := 30327
  code := ⟨"12 bcd,aef,afg,ahi,bij,bklc,clJ,dJK,dKLe,eGH,fHIl,fkIg",12,0x485000a1000a100014001000401404045,[0x228404,0xce9b0806,0x2440c05,0x78a4615,0x1aca14,0xad93ce16,0x1547c9026,0x133755636,0x659444,0x5dda54,0x855c64,0x7d2274,0x126de085,0x11b32695,0x5a8a3,0x56eb3,0x5eb03,0x52d13]⟩
  orientation := row30327Orientation
  cuts := row30327Cuts
  tree := tree30327
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
