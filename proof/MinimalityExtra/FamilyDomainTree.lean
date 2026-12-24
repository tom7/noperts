module

public import MinimalityExtra.FamilyDomainCheck

/-!
# The tree for the 49 cubes

`check_tree`: The tree cuts the box of the parameters `x, z, m` into 1144 boxes. In each of them, one of the conditions for symmetric Noperts
fails, or the solids are similar to members of the Septopert's family in the 49 cubes. The kernel checks this.
-/

@[expose] public section

-- One test after the other, to save memory.
set_option Elab.async false

namespace NearSept.Domain

set_option maxRecDepth 100000 in
/-- The tree, see `Tree`. -/
def tree : Tree :=
  .m (.x (.z .low (.m (.x .gap (.z (.m (.x .gap (.z (.m (.x .gap (.z (.m (.slide 803) .low) .gap)) .low) .gap)) .low)
  .gap)) .low)) (.z (.m (.x (.z .low (.m (.x (.z .low (.m (.x (.slide 747) (.z (.slide 713) (.m (.x (.slide 692) (.z
  (.slide 676) (.m (.x (.slide 664) (.z (.slide 656) (.m (.x (.slide 649) (.z (.slide 645) (.m (.x (.slide 642) (.z
  (.slide 640) (.m (.x (.slide 638) (.z (.slide 637) .edge)) (.slide 641)))) (.slide 648)))) (.slide 662)))) (.slide
  687)))) .low))) .low)) (.z (.slide 708) (.m (.x (.z (.slide 680) (.m (.x (.z (.slide 660) (.m (.x (.z (.slide 648)
  (.m (.x (.z (.slide 641) (.m (.x (.z (.slide 638) (.m .edge (.slide 639))) (.z (.m .edge (.slide 638)) .edge))
  (.slide 644))) (.z (.m (.x (.z (.slide 635) .edge) .edge) (.slide 641)) (.m .edge (.slide 640)))) (.slide 653))) (.z
  (.m (.x (.z (.slide 635) (.m .edge (.slide 637))) (.z (.slide 630) .edge)) (.slide 647)) (.m (.x (.z (.m .edge
  (.slide 637)) .edge) .edge) (.slide 645)))) (.slide 671))) (.z (.m (.x (.z (.slide 634) (.m (.slide 626) (.slide
  640))) (.z (.slide 627) (.m .edge (.slide 632)))) (.slide 658)) (.m (.x (.z (.m .edge (.slide 639)) .edge) .edge)
  (.slide 656)))) (.slide 703))) (.z (.m (.x (.slide 632) (.z (.slide 619) (.m .edge (.slide 630)))) (.slide 675)) (.m
  (.x (.z (.m .edge (.slide 643)) (.m .edge (.x (.slide 644) .edge))) .edge) (.slide 674)))) .low))) .low)) (.z
  (.slide 579) (.m (.x (.z (.m (.x (.slide 627) (.z (.slide 603) (.m .edge (.slide 626)))) .low) (.m (.x (.z (.m (.x
  (.z (.m .edge (.slide 619)) .edge) .edge) (.slide 649)) (.m .edge (.slide 648))) (.z (.m .edge (.slide 626)) .edge))
  (.slide 703))) (.z (.m (.x (.z (.m .edge (.slide 605)) (.m .edge (.slide 605))) .edge) (.slide 655)) (.m .edge
  (.slide 662)))) .low))) .low) (.m (.x (.z (.m (.x (.z (.m (.x (.z (.m (.x (.z (.slide 725) (.m (.x .gap (.z (.slide
  708) .gap)) (.slide 736))) (.z (.slide 706) (.m (.x (.z (.slide 694) (.m (.x .gap (.z (.m (.x .gap (.z (.slide 683)
  .gap)) (.slide 687)) .gap)) (.slide 700))) (.z (.m (.x (.z (.slide 680) (.m (.x (.slide 677) (.z (.slide 675)
  .cubes)) (.slide 683))) (.z (.slide 676) (.m (.x (.z (.slide 672) .cubes) .cubes) (.slide 678)))) (.slide 692)) (.m
  (.x (.z (.m .cubes (.slide 682)) (.m (.x .gap (.z .cubes .gap)) (.x .gap (.z (.slide 680) .gap)))) (.z (.m .cubes
  (.slide 677)) (.m .cubes (.x (.z (.m (.x (.slide 677) .cubes) (.slide 680)) (.m .cubes (.slide 679))) .cubes))))
  (.slide 691)))) (.slide 717)))) .low) (.m (.x .gap (.z (.m (.x .gap (.z (.m (.x .gap (.z (.m (.x .gap (.z .cubes
  .gap)) (.x .gap .cubes)) .gap)) (.x .gap (.z (.m (.x .gap (.z (.slide 682) .gap)) (.slide 691)) .gap))) .gap)) (.x
  .gap (.slide 710))) .gap)) (.slide 771))) (.z (.m (.x (.z (.m (.x (.z (.slide 679) (.m (.x (.slide 672) (.z (.slide
  668) (.m (.x (.slide 665) (.z (.slide 663) (.m .cubes (.slide 664)))) (.slide 671)))) (.slide 685))) (.z (.slide
  670) (.m (.x (.z (.slide 664) (.m .cubes (.slide 667))) (.z (.m (.x (.z (.slide 657) .cubes) (.z (.slide 655)
  .cubes)) (.slide 663)) (.m .cubes (.slide 662)))) (.slide 676)))) (.slide 702)) (.m (.x (.z (.m (.x (.z (.m .cubes
  (.slide 675)) .cubes) (.z (.m .cubes (.slide 670)) .cubes)) (.slide 683)) (.m (.x (.z (.m (.x .cubes .cubes) .cubes)
  .cubes) (.z .cubes .cubes)) (.x (.slide 684) (.z (.slide 680) (.m (.x (.z (.slide 676) (.m .cubes (.slide 678)))
  .cubes) (.slide 683)))))) (.z (.m (.x (.z (.m .cubes (.slide 666)) (.m .cubes (.x .cubes (.z (.m .cubes (.slide
  666)) .cubes)))) (.z .cubes (.m .cubes (.x (.z .cubes .cubes) .cubes)))) (.slide 674)) (.m .cubes (.x (.z (.m .cubes
  (.slide 679)) (.m .cubes (.slide 678))) (.z (.m (.x (.z (.slide 668) .cubes) (.z (.m .cubes (.slide 668)) .cubes))
  (.slide 675)) (.m .cubes (.slide 674))))))) (.slide 700))) (.z (.m (.x (.z (.m (.x (.z (.slide 657) (.m (.x (.slide
  653) .cubes) (.slide 659))) (.z (.slide 652) (.m .cubes (.slide 655)))) (.slide 669)) (.m (.x (.z (.m (.x (.z (.m
  .cubes (.slide 654)) .cubes) .cubes) (.slide 659)) (.m .cubes (.x (.slide 659) .cubes))) .cubes) (.slide 667))) (.z
  (.m (.x (.z (.m (.x (.z (.slide 646) (.m (.x (.slide 644) (.z (.slide 643) .cubes)) (.slide 647))) (.z (.slide 643)
  (.m (.x (.z (.m .cubes (.slide 643)) .cubes) (.z (.m (.x .cubes (.z (.m .cubes (.slide 640)) .cubes)) (.slide 642))
  .cubes)) (.slide 645)))) (.slide 652)) (.m (.x .cubes (.z (.m .cubes (.slide 644)) .cubes)) (.slide 651))) (.z (.m
  (.x (.z (.m (.x (.z (.slide 640) (.m (.x (.z (.slide 639) (.m (.x (.slide 639) .edge) (.slide 640))) (.z (.slide
  639) (.m .edge (.slide 639)))) (.slide 641))) (.z (.m (.x (.slide 638) .edge) (.slide 640)) (.m .edge (.slide
  640)))) (.slide 643)) (.m (.x (.z (.m (.x (.z (.m .edge (.slide 639)) .edge) .edge) (.slide 641)) (.m .edge (.x (.z
  (.slide 641) .cubes) (.z (.slide 640) .edge)))) (.z (.m .edge (.x (.slide 640) .edge)) .edge)) (.slide 643))) (.z
  (.m (.x (.z (.m .edge (.slide 639)) .edge) .edge) (.slide 641)) (.m .edge (.x (.slide 641) .edge)))) (.slide 647))
  (.m (.x (.z (.m .cubes (.x (.z (.slide 643) .cubes) (.z (.m .edge (.slide 643)) (.m .edge (.slide 643))))) .cubes)
  .edge) (.x (.slide 648) (.z (.slide 646) (.m (.x (.z (.slide 644) .edge) .edge) (.slide 647))))))) (.slide 660)) (.m
  (.x .cubes (.z (.m .edge (.x (.z (.m .cubes (.slide 649)) .cubes) (.z (.m .edge (.slide 647)) .cubes))) (.m .edge
  (.x .cubes .edge)))) (.x (.slide 661) (.z (.slide 657) (.m (.x .cubes (.z (.slide 652) .cubes)) (.slide 660)))))))
  (.slide 685)) (.m (.x (.z (.m .cubes (.x (.z (.slide 668) (.m (.x (.z (.slide 665) (.m (.x (.slide 663) .cubes)
  (.slide 666))) (.z (.slide 663) (.m .cubes (.slide 664)))) (.slide 671))) (.z (.m .cubes (.slide 668)) (.m .cubes
  (.slide 667))))) (.m (.x (.z (.m (.x (.z .cubes (.m (.x .cubes .edge) .cubes)) (.z (.m .edge .cubes) (.m .edge (.x
  .cubes .edge)))) .cubes) (.m (.x (.z (.m .edge .cubes) .edge) .edge) (.x .cubes (.z .cubes (.m .edge .cubes))))) (.z
  (.m .edge .cubes) (.m .edge (.x (.z (.m .edge (.x .cubes .edge)) .edge) .edge)))) (.x (.z (.m (.x (.z (.m (.x .cubes
  .cubes) (.slide 666)) .cubes) .cubes) (.slide 670)) (.m .cubes (.x (.z (.slide 671) .cubes) (.z (.m (.x (.slide 667)
  .cubes) (.slide 670)) .cubes)))) (.z (.m (.x .cubes (.z .cubes (.m .cubes .cubes))) (.x (.slide 667) .cubes)) (.m
  (.x .cubes (.z (.m (.x (.z .cubes .edge) .edge) .cubes) (.m .edge (.x .cubes (.z (.m .edge .cubes) .edge)))))
  .cubes))))) (.z (.m (.x (.z .cubes (.m .edge .cubes)) .edge) .cubes) (.m .edge (.x (.z (.m .cubes (.x (.z .cubes (.m
  (.x .cubes (.z .cubes (.m .cubes .cubes))) (.slide 665))) (.z .cubes (.m .cubes (.slide 662))))) (.m (.x (.z (.m
  .edge (.x (.z (.m .edge (.x .cubes .edge)) .edge) .edge)) .edge) .edge) (.x (.z (.m (.x .cubes (.z (.m (.x .cubes
  .edge) .cubes) (.m .edge .cubes))) .cubes) (.m (.x .cubes .edge) .cubes)) (.z (.m .edge (.x (.z .cubes (.m (.x
  .cubes .edge) (.slide 663))) (.z (.m .edge (.slide 663)) (.m .edge (.slide 662))))) (.m .edge (.x (.z (.m .edge
  .cubes) (.m .edge .cubes)) .edge)))))) (.z (.m .edge .cubes) .edge))))) (.x (.slide 687) (.z (.slide 679) (.m (.x
  (.slide 672) (.z (.slide 669) (.m (.x (.z (.slide 666) (.m (.x (.z (.slide 664) (.m .edge (.slide 665))) .edge)
  (.slide 667))) (.z (.m .edge (.slide 665)) (.m .edge (.slide 665)))) (.slide 672)))) (.slide 685))))))) (.slide
  732)) (.m (.x (.z (.m (.x (.z (.m (.x (.z .cubes (.m (.x .gap (.z (.m .cubes .cubes) .gap)) (.x .gap .cubes))) (.z
  .cubes (.m (.x (.z .cubes (.m .cubes (.x .gap .cubes))) .cubes) .cubes))) (.x (.z (.m .cubes (.slide 686)) (.m
  .cubes (.x .gap .cubes))) (.z (.m .cubes (.slide 682)) .cubes))) (.m (.x .gap (.z (.m (.x .gap (.z (.m .cubes (.x
  .gap (.z .cubes .gap))) .gap)) (.x .gap (.z (.m (.x .gap .cubes) .cubes) .gap))) .gap)) (.x .gap (.z .cubes .gap))))
  (.z (.m (.x (.z .cubes (.m .cubes .cubes)) (.z .cubes (.m (.x .cubes .edge) .cubes))) (.x (.z (.m .cubes (.x (.slide
  678) (.z (.slide 676) .cubes))) .cubes) .cubes)) (.m (.x (.z (.m (.x (.z .cubes (.m .cubes (.x .gap (.z .cubes
  .gap)))) .cubes) (.x (.z .cubes (.m (.x .gap (.z (.m (.x .gap .cubes) .cubes) .gap)) .cubes)) (.z .cubes (.m (.x (.z
  .cubes (.m (.x .gap .edge) .cubes)) (.z .cubes (.m .edge .cubes))) .cubes)))) (.m (.x .gap .edge) (.x .gap (.z (.m
  (.x .gap .edge) (.x .gap (.z .cubes .gap))) .gap)))) (.z (.m .edge (.x (.z .cubes (.m .edge .cubes)) .cubes)) (.m
  .edge (.x (.z (.m .edge (.x (.z .cubes .edge) .edge)) .edge) .edge)))) (.x (.z .cubes (.m (.x .gap (.z .cubes .gap))
  .cubes)) (.z .cubes (.m (.x (.z .cubes (.m (.x .gap (.z .cubes .gap)) .cubes)) (.z .cubes (.m .edge .cubes)))
  .cubes)))))) (.x (.z (.slide 702) (.m (.x .gap (.z (.slide 691) .gap)) (.slide 707))) (.z (.m (.x (.slide 688) (.z
  (.slide 684) (.m (.x (.slide 681) .cubes) (.slide 687)))) (.slide 700)) (.m (.x (.z (.m .cubes (.slide 690)) (.m (.x
  .gap (.z .cubes .gap)) (.slide 690))) (.z (.m .cubes (.slide 686)) (.m .cubes (.x (.slide 686) .cubes)))) (.slide
  699))))) (.m (.x .gap (.z (.m (.x .gap .edge) (.x .gap (.z (.m (.x .gap .edge) (.x .gap (.z .cubes .gap))) .gap)))
  .gap)) (.x .gap (.z (.m (.x .gap (.z (.m .cubes (.x .gap .cubes)) .gap)) (.x .gap (.z (.slide 696) .gap))) .gap))))
  (.z (.m (.x (.z (.m (.x (.z (.m .edge (.x .cubes (.z (.m .edge .cubes) .edge))) (.m .edge (.x (.z .cubes .edge)
  .edge))) .edge) (.x .cubes (.z (.m (.x (.z (.m (.x .cubes .edge) .cubes) (.m .edge .cubes)) (.z (.m .edge (.x .cubes
  .edge)) .edge)) .cubes) (.m .edge (.x .cubes (.z (.m .edge .cubes) (.m .edge .cubes))))))) (.m .edge (.x (.z (.m (.x
  .cubes .edge) .cubes) (.m .edge .cubes)) (.z (.m .edge (.x .cubes .edge)) .edge)))) (.z (.m .edge (.x (.z (.m .edge
  (.x (.z (.m .edge (.x .cubes (.z .cubes (.m .edge .cubes)))) (.m .edge (.x .cubes .edge))) .edge)) .edge) .edge))
  .edge)) (.x (.z (.m (.x (.z (.slide 680) (.m .cubes (.slide 683))) (.z (.m (.x (.z (.slide 673) .cubes) .cubes)
  (.slide 679)) (.m .cubes (.slide 678)))) (.slide 692)) (.m (.x (.z .cubes (.m .cubes (.x (.z .cubes .cubes)
  .cubes))) .cubes) (.slide 690))) (.z (.m (.x (.z (.m (.x .cubes (.z (.m (.x .cubes (.z (.m .edge (.slide 665))
  .edge)) (.slide 669)) (.m (.x (.z .cubes .edge) .edge) .cubes))) (.slide 675)) (.m (.x .cubes (.z (.m .edge (.x
  .cubes (.z .cubes .edge))) (.m .edge (.x .cubes .edge)))) (.x (.slide 675) (.z (.slide 673) (.m .cubes (.slide
  675)))))) (.z (.m (.x (.z (.m .edge (.slide 667)) (.m .edge (.x (.z (.slide 667) .edge) .edge))) .edge) (.slide
  671)) (.m .edge (.x (.z (.slide 671) (.m (.x (.z (.slide 670) .edge) .edge) (.slide 673))) (.z (.m .edge (.slide
  671)) .edge))))) (.slide 684)) (.m (.x (.z (.m (.x (.z (.m .edge .cubes) (.m .edge .cubes)) .edge) .cubes) (.m .edge
  (.x .cubes (.z (.m .edge .cubes) .edge)))) (.z (.m .edge (.x (.z (.m .edge (.slide 673)) .edge) .edge)) .edge)) (.x
  (.z (.slide 685) (.m .cubes (.slide 687))) (.z (.slide 680) (.m (.x (.z (.slide 677) (.m .edge (.slide 679))) (.z
  (.m .edge (.slide 677)) .edge)) (.slide 683)))))))) (.m (.x (.z (.m .edge (.x (.z (.m .edge (.x (.z .cubes (.m .edge
  .cubes)) .edge)) .edge) .edge)) .edge) .edge) (.x (.z (.m (.x (.z .cubes (.m (.x .gap (.z .cubes .gap)) .cubes)) (.z
  (.m (.x .cubes .edge) .cubes) (.m .edge .cubes))) (.x (.z (.slide 691) (.m .cubes (.slide 694))) (.z (.m (.x (.z
  (.slide 685) .cubes) (.z (.m .cubes (.slide 685)) .cubes)) (.slide 691)) (.m .cubes (.slide 690))))) (.m (.x .gap
  (.z (.m .edge (.x .gap .edge)) .gap)) (.x .gap (.z .cubes .gap)))) (.z (.m (.x (.z (.m .edge (.x .cubes .edge))
  .edge) .edge) (.x (.z (.m (.x (.z .cubes (.m .cubes (.slide 682))) .cubes) (.slide 687)) (.m .cubes (.x (.slide 687)
  (.z (.slide 685) (.m .cubes (.slide 687)))))) (.z (.m (.x (.z (.m .edge .cubes) .edge) .edge) (.slide 683)) (.m
  .edge (.x (.z (.m (.x (.slide 682) .edge) (.slide 685)) (.m .edge (.slide 685))) (.z (.m .edge (.slide 683))
  .edge)))))) (.m .edge (.x (.z (.m (.x .cubes .edge) .cubes) (.m .edge .cubes)) (.z (.m .edge (.x .cubes .edge))
  .edge)))))))) (.x (.slide 737) (.z (.slide 722) (.m (.x (.slide 710) (.z (.slide 702) (.m (.x (.z (.slide 696) (.m
  (.x .gap (.z (.slide 691) .gap)) (.slide 699))) (.z (.slide 692) (.m .cubes (.slide 695)))) (.slide 708)))) (.slide
  733))))))) .low) (.m (.x .gap (.z (.m (.x .gap (.z (.m .edge (.x .gap (.z (.m .edge (.x .gap .edge)) .gap))) .gap))
  (.x .gap (.z (.m (.x .gap (.z (.m (.x .gap (.z (.m .edge (.x .gap (.z (.slide 694) .gap))) .gap)) (.slide 707))
  .gap)) (.slide 731)) .gap))) .gap)) (.x .gap (.z (.slide 801) .gap)))) (.z (.m (.x (.z (.m (.x (.z (.m (.x (.z (.m
  (.x (.z (.m (.x (.z (.m .edge (.slide 639)) .edge) .edge) (.slide 643)) (.m .edge (.x (.z (.m .edge (.slide 646))
  (.m .edge (.slide 645))) .edge))) .edge) (.slide 652)) (.m .edge (.x (.z (.m (.slide 649) (.slide 657)) (.m (.x (.z
  (.m .edge (.slide 652)) .edge) .edge) (.slide 656))) (.z (.m .edge (.slide 653)) (.m .edge (.slide 652)))))) (.z (.m
  .edge (.x (.z (.slide 646) (.m .edge (.slide 649))) .edge)) .edge)) (.slide 669)) (.m (.x (.z (.m .edge (.x (.z (.m
  .edge (.x (.slide 656) (.z (.slide 654) .edge))) (.m .edge (.x .cubes .edge))) .edge)) .edge) .edge) (.x (.z (.slide
  671) (.m (.x (.z (.m (.x (.slide 662) .edge) (.slide 668)) (.m .edge (.slide 668))) (.z (.m .edge (.slide 664))
  .edge)) (.slide 677))) (.z (.m (.x (.z (.slide 658) .edge) .edge) (.slide 670)) (.m .edge (.slide 669)))))) (.z (.m
  .edge (.x (.z (.slide 658) (.m .edge (.slide 664))) (.z (.slide 650) .edge))) (.m .edge (.x (.z (.m .edge (.slide
  662)) .edge) .edge)))) (.slide 701)) (.m (.x (.z (.m .edge (.x (.z (.m (.x (.z (.m .edge (.x (.z (.slide 668) .edge)
  .edge)) .edge) .edge) (.x (.slide 677) (.z (.slide 674) (.m .edge (.slide 677))))) (.m .edge (.x (.z (.m (.x (.z
  (.slide 674) .edge) .edge) (.slide 680)) (.m .edge (.slide 679))) (.z (.m .edge (.slide 676)) .edge)))) (.z (.m
  .edge (.x (.z (.slide 670) .edge) .edge)) .edge))) (.m .edge (.x (.z (.m .edge (.x (.z (.m .edge (.x (.z (.slide
  680) .edge) .edge)) .edge) .edge)) .edge) .edge))) .edge) (.x (.z (.slide 706) (.m (.x (.z (.m (.x (.slide 689) (.z
  (.slide 686) (.m .edge (.slide 689)))) (.slide 701)) (.m (.x (.z (.m .edge (.slide 692)) (.m .edge (.slide 691)))
  .edge) (.slide 700))) (.z (.m .edge (.slide 694)) (.m .edge (.slide 693)))) (.slide 717))) (.z (.m (.x (.z (.slide
  681) (.m .edge (.slide 687))) .edge) (.slide 704)) (.m .edge (.slide 703)))))) (.z (.m .edge (.x (.z (.slide 679)
  (.m (.x (.slide 668) .edge) (.slide 691))) (.z (.slide 666) (.m .edge (.slide 678))))) (.m .edge (.x (.z (.m .edge
  (.slide 690)) .edge) .edge)))) (.slide 757)) (.m (.x (.z (.m .edge (.x (.z (.m (.x (.z (.m .edge (.x (.slide 701)
  (.z (.slide 697) (.m .edge (.slide 700))))) (.m .edge (.x .gap .edge))) .edge) (.slide 716)) (.m .edge (.x .gap (.z
  (.m .edge (.slide 717)) .gap)))) (.z (.m .edge (.x (.z (.slide 705) (.m .edge (.slide 711))) .edge)) .edge))) (.m
  .edge (.x .gap .edge))) .edge) (.x (.z (.slide 772) (.m (.x .gap (.z (.m (.x .gap .edge) (.slide 751)) .gap)) .low))
  (.z (.m (.x (.slide 726) (.z (.slide 713) .edge)) .low) (.m (.x (.z (.m .edge (.slide 737)) .edge) .edge) (.slide
  768))))))) .low) (.m (.x .gap (.z (.m .edge (.x .gap (.z (.m .edge (.x .gap (.z (.slide 761) .gap))) .gap))) .gap))
  (.x .gap (.z .low .gap)))) (.z (.m (.x (.z (.m .edge (.x (.slide 718) (.z (.slide 695) (.m .edge (.slide 718)))))
  (.m .edge (.x (.z (.m .edge (.slide 742)) (.m .edge (.slide 743))) .edge))) (.z (.m .edge (.x (.z (.slide 674)
  .edge) .edge)) .edge)) (.slide 799)) (.m .edge (.x (.z (.slide 840) (.m (.x .gap (.z (.m .edge .low) .gap)) .low))
  (.z (.m (.x (.slide 755) .edge) .low) (.m .edge .low)))))) .low))) .low

/-- The 49 cubes, see `MinimalityExtra.septopertFamilyCubes`. -/
def cubes : List Cb := [⟨-80, -16, -48, 16⟩, ⟨-80, -16, -16, 16⟩, ⟨-80, 16, -48, 16⟩, ⟨-80, 16, -16, 16⟩, ⟨-48, -16, -48, 16⟩, ⟨-48, -16, -16, 16⟩, ⟨-48, -16, 16, 16⟩,
  ⟨-48, 16, -48, 16⟩, ⟨-48, 16, -16, 16⟩, ⟨-48, 16, 16, 16⟩, ⟨-48, 48, -48, 16⟩, ⟨-48, 48, -16, 16⟩, ⟨-16, -16, -80, 16⟩, ⟨-16, -16, -48, 16⟩,
  ⟨-16, -16, -16, 16⟩, ⟨-16, -16, 16, 16⟩, ⟨-16, -16, 48, 16⟩, ⟨-16, 16, -80, 16⟩, ⟨-16, 16, -48, 16⟩, ⟨-16, 16, -16, 16⟩, ⟨-16, 16, 16, 16⟩,
  ⟨-16, 48, -48, 16⟩, ⟨-16, 48, -16, 16⟩, ⟨-16, 48, 16, 16⟩, ⟨-16, 80, -48, 16⟩, ⟨-16, 80, -16, 16⟩, ⟨16, -48, 16, 16⟩, ⟨16, -48, 48, 16⟩,
  ⟨16, -48, 80, 16⟩, ⟨16, -16, -48, 16⟩, ⟨16, -16, -16, 16⟩, ⟨16, -16, 16, 16⟩, ⟨16, -16, 48, 16⟩, ⟨16, -16, 80, 16⟩, ⟨16, 16, -48, 16⟩,
  ⟨16, 16, -16, 16⟩, ⟨16, 16, 16, 16⟩, ⟨16, 16, 48, 16⟩, ⟨16, 48, -16, 16⟩, ⟨16, 48, 16, 16⟩, ⟨48, -48, 16, 16⟩, ⟨48, -48, 48, 16⟩,
  ⟨48, -48, 80, 16⟩, ⟨48, -16, 16, 16⟩, ⟨48, -16, 48, 16⟩, ⟨48, -16, 80, 16⟩, ⟨48, 16, 16, 16⟩, ⟨48, 16, 48, 16⟩, ⟨80, -48, 80, 16⟩]

set_option maxRecDepth 100000 in
theorem check_others : check cubes false tree root = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_cubes : check cubes true tree root = true := by decide +kernel

theorem check_tree : ∀ b, check cubes b tree root = true
  | false => check_others
  | true => check_cubes

end NearSept.Domain
