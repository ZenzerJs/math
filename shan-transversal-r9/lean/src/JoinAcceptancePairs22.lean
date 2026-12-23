namespace JoinAcceptancePairs22
theorem joined {A B C Z : Prop} (consume : C → B → Z) (supply : A → B → C) : A → B → Z :=
  fun a b => consume (supply a b) b
#print axioms joined
end JoinAcceptancePairs22
