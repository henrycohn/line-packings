module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box15

/-! # Ordered-face row 30657

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30657 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30657_0) (box30657_1)) (.split (204896190859312) (box30657_2) (box30657_3))) (.split (206004498580110) (.split (205635062673177) (box30657_4) (box30657_5)) (.split (206373934487043) (box30657_6) (box30657_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30657_8) (box30657_9)) (.split (207851678114774) (box30657_10) (box30657_11))) (.split (208959985835573) (.split (208590549928640) (box30657_12) (box30657_13)) (.split (209329421742506) (box30657_14) (box30657_15))))

theorem tree30657_checked : tree30657.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30657_0_checked box30657_1_checked) (CoherenceTree.withAngles_split_of box30657_2_checked box30657_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30657_4_checked box30657_5_checked) (CoherenceTree.withAngles_split_of box30657_6_checked box30657_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30657_8_checked box30657_9_checked) (CoherenceTree.withAngles_split_of box30657_10_checked box30657_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30657_12_checked box30657_13_checked) (CoherenceTree.withAngles_split_of box30657_14_checked box30657_15_checked))))

def case30657 : FaceCase 12 Order12.bounds tab12 where
  index := 30657
  code := ⟨"12 bcd,aef,agh,aij,bjH,bkg,cflJ,cEKi,dhKL,dLGe,fHIl,gkIJ",12,0x684000a10002140404008410400404045,[0x4628405,0x6838805,0x2448c05,0x79a4615,0x35b4a15,0x57c4e15,0xaa3d025,0x9755635,0xe4cd845,0xd921e55,0x95e064,0x8da674,0x65a8a4,0xaddab4,0x4ecc3,0x5e4d3,0x42ae3,0x522f3,0x5eb03,0x52d13]⟩
  orientation := row30657Orientation
  cuts := row30657Cuts
  tree := tree30657
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30657_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
