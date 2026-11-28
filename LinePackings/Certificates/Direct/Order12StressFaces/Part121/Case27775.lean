module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Box11

/-! # Ordered-face row 27775

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27775 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27775_0) (.split (206004498580110) (box27775_1) (.split (206373934487043) (box27775_2) (box27775_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27775_4) (box27775_5)) (.split (207851678114774) (box27775_6) (box27775_7))) (.split (208959985835573) (.split (208590549928640) (box27775_8) (box27775_9)) (.split (209329421742506) (box27775_10) (box27775_11))))

theorem tree27775_checked : tree27775.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27775_0_checked (CoherenceTree.withAngles_split_of box27775_1_checked (CoherenceTree.withAngles_split_of box27775_2_checked box27775_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27775_4_checked box27775_5_checked) (CoherenceTree.withAngles_split_of box27775_6_checked box27775_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27775_8_checked box27775_9_checked) (CoherenceTree.withAngles_split_of box27775_10_checked box27775_11_checked))))

def case27775 : FaceCase 12 Order12.bounds tab12 where
  index := 27775
  code := ⟨"12 bcd,adef,agh,aijb,bjHf,bekl,clJ,cEK,dKLj,diGe,fHI,fIg",12,0x85000a10012140004008400410404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0x29023,0x3cd234,0x25633,0xe4cd845,0xd921e55,0x4a063,0x46673,0x551e84,0x755694,0xb468a4,0xac2eb4,0x9c6cc4,0xbc24d4]⟩
  orientation := row27775Orientation
  cuts := row27775Cuts
  tree := tree27775
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27775_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
