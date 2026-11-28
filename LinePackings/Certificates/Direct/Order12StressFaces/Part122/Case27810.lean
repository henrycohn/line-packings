module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Box10

/-! # Ordered-face row 27810

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27810 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27810_0) (.split (206004498580110) (box27810_1) (box27810_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27810_3) (box27810_4)) (.split (207851678114774) (box27810_5) (box27810_6))) (.split (208959985835573) (.split (208590549928640) (box27810_7) (box27810_8)) (.split (209329421742506) (box27810_9) (box27810_10))))

theorem tree27810_checked : tree27810.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27810_0_checked (CoherenceTree.withAngles_split_of box27810_1_checked box27810_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27810_3_checked box27810_4_checked) (CoherenceTree.withAngles_split_of box27810_5_checked box27810_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27810_7_checked box27810_8_checked) (CoherenceTree.withAngles_split_of box27810_9_checked box27810_10_checked))))

def case27810 : FaceCase 12 Order12.bounds tab12 where
  index := 27810
  code := ⟨"12 bcd,adef,agh,aijb,bjHkf,bekg,cfl,cEK,dKL,dLe,eHIf,gIJ",12,0x284000a14000140004008410410404145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x448c24,0x29023,0x3cd234,0x25633,0x1c99d9846,0x1b7921e56,0x95e064,0x8da674,0x51e83,0x2a883,0x55693,0x3aa93,0xcb468a5,0x1585dab5]⟩
  orientation := row27810Orientation
  cuts := row27810Cuts
  tree := tree27810
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27810_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
